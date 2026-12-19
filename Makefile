# The default target needs only TeX and the supplied vector figures.
PYTHON ?= python3
LATEXMK ?= latexmk
export PYTHONDONTWRITEBYTECODE := 1
export SOURCE_DATE_EPOCH := 1797652800
export FORCE_SOURCE_DATE := 1
export TZ := UTC
export MPLCONFIGDIR := $(CURDIR)/work/matplotlib

.PHONY: paper certificate closure check precheck figures positive independent reproduce inspect
paper:
	mkdir -p work/build output/pdf
	cd manuscript && $(LATEXMK) -norc -pdf -interaction=nonstopmode -halt-on-error -outdir=../work/build collective-canards.tex
	cp work/build/collective-canards.pdf output/pdf/collective-canards.pdf

certificate:
	$(PYTHON) reproduce/enclose.py

closure:
	$(PYTHON) reproduce/closure.py

check: certificate closure
	$(PYTHON) reproduce/check.py

# Check both existing tables before writing either. With neither table
# present, the figures can be generated from the equations alone.
precheck:
	@if test -e reproduce/data/rise.csv || test -e reproduce/data/width.csv; then \
		$(MAKE) check; \
	else \
		echo "No input tables present. Generating both from the equations."; \
	fi

figures: precheck
	$(PYTHON) reproduce/figures.py

positive:
	$(PYTHON) reproduce/stationary.py

independent:
	$(PYTHON) reproduce/independent.py

# Invoke check again in a new make process to test the regenerated tables.
reproduce: figures
	$(MAKE) paper
	$(MAKE) check
	$(MAKE) positive

inspect: paper
	$(PYTHON) checks/inspect_pdf.py
