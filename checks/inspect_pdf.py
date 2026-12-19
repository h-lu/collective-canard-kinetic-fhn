"""Check the English article's references, PDF links, fonts and text margins.

Run with assertions enabled after make paper. With --render, save a PNG of
each page in work/pages for visual inspection. All checks run offline.
"""
import argparse
from collections import Counter
from pathlib import Path
import re
import subprocess

import pdfplumber
from pypdf import PdfReader


ROOT = Path(__file__).resolve().parents[1]
PDF = ROOT / "output" / "pdf" / "collective-canards.pdf"


def source_links():
    tex = "\n".join(p.read_text(encoding="utf-8")
                    for p in sorted((ROOT / "manuscript").glob("*.tex")))
    refs = re.findall(r"\\(?:eqref|ref)\{([^}]+)\}", tex)
    labels = re.findall(r"\\label\{([^}]+)\}", tex)
    cites = re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}", tex)
    bib = re.findall(r"\\bibitem\{([^}]+)\}", tex)
    assert set(refs) <= set(labels)
    assert len(labels) == len(set(labels)) and len(bib) == len(set(bib))
    assert set(bib) == {key for group in cites for key in group.split(",")}
    print(len(labels), "unique labels,", len(refs), "references,",
          len(bib), "works cited in", len(cites), "places")
    urls = set(re.findall(r"\\href\{([^}]+)\}", tex))
    versions = re.findall(r"\\href\{([^}]+)\}\{arXiv:([^}]+)\}", tex)
    assert len(versions) == 9
    for url, tag in versions:
        assert re.search(r"v[1-9][0-9]*$", tag)
        assert url == "https://arxiv.org/abs/" + tag, (tag, url)
    print(len(versions), "arXiv destinations match the printed versions")
    return urls


def pdf_links(expected):
    reader = PdfReader(PDF)
    targets = reader.named_destinations
    actions, seen = Counter(), set()
    for page in reader.pages:
        for ref in page.get("/Annots", []):
            obj = ref.get_object()
            assert obj["/Subtype"] == "/Link"
            if "/A" not in obj:
                assert obj["/Dest"] in targets
                continue
            action = obj["/A"].get_object()
            kind = action["/S"]
            actions[kind] += 1
            if kind == "/GoTo":
                assert action["/D"] in targets, action["/D"]
            elif kind == "/URI":
                url = action["/URI"]
                assert url.startswith("https://")
                seen.add(url)
            else:
                raise ValueError(kind)
    assert seen == expected, seen ^ expected
    print(len(reader.pages), "pages,", dict(actions), len(seen), "unique URLs")


def layout():
    fonts = subprocess.check_output(["pdffonts", PDF], text=True).splitlines()[2:]
    assert fonts and all("Type 3" not in f and re.search(r"yes\s+yes\s+yes", f)
                         for f in fonts)
    margins = []
    with pdfplumber.open(PDF) as doc:
        for number, page in enumerate(doc.pages, 1):
            chars = page.chars
            text = "".join(c["text"] for c in chars)
            assert len(text) > 200 and not page.images, number
            assert not re.search(r"\ufffd|\(cid:|\?\?|FIXME|TODO", text), number
            edges = (min(c["x0"] for c in chars),
                     min(c["top"] for c in chars),
                     page.width - max(c["x1"] for c in chars),
                     page.height - max(c["bottom"] for c in chars))
            assert min(edges) > 10, (number, edges)
            margins.append(edges)
            page.close()
    print(len(fonts), "embedded font subsets, minimum text margins L/T/R/B (pt)",
          tuple(round(min(t), 2) for t in zip(*margins)))


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--render", action="store_true")
    args = parser.parse_args()
    pdf_links(source_links())
    layout()
    if args.render:
        folder = ROOT / "work" / "pages"
        folder.mkdir(exist_ok=True, parents=True)
        subprocess.run(["pdftoppm", "-png", "-scale-to", "1430", PDF,
                        folder / "paper"], check=True)


if __name__ == "__main__":
    main()
