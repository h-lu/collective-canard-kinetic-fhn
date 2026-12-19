# Enclosure of one limiting coefficient

This independent evaluation of the example in Appendix B needs only the Python standard library. Run it from the package root with assertions enabled.

```sh
python3 reproduce/enclose.py
```

It encloses one number in the limiting problem. It supplies no finite-$\varepsilon$ error bounds, cycle existence test or PDE simulation. The sign proof in Appendix A and the existence and instability results are independent of this calculation.

## Target

Here $K=128$, $b=127/256$, $a=a_0$, $D_*=0$, $R=3/2$. Write

$$
l=\tfrac34(1-\sqrt5),\quad A(z)=K-2z+z^2,\quad
P(z)=1-bz+bz^2/3,\quad H=A^2P,\quad N=4-2z .
$$

The variance on the rise solves $HT'=N-NA(1+bA)T$ with $T(l)=T(R)$. For the pair

$$
HU'=NA(1+bA)U,\quad HV'=NU,\quad (U(0),V(0))=(1,0)
$$

we have $(UT)'=V'$ and

$$
\tau_0(R)=T(0)=\frac{U(l)V(R)-U(R)V(l)}{U(R)-U(l)}.
$$

The denominator is positive. The script checks the lower bound of its enclosure. The coefficient of the width between $R_{\min}$ and $R$ is

$$
\mathcal C(R)=\frac{\lambda_{\mathrm c}\chi_0}{\beta^2}
\left(\frac{1}{K(1+bK)}-\tau_0(R)\right),
\quad
\beta=\frac{b-1/2}{K}+\frac{1}{K^2},\quad
\lambda_{\mathrm c}=\frac{1+2b}{8},\quad
\chi_0=\frac{b+1/2}{K^2}.
$$

For this example $\beta=1/32768$ and $\lambda_{\mathrm c}/\beta=8160$.

## Enclosures

Each local pair $(u,v)$ starts at $(1,0)$ at the rational center $c$. These use the same differential equations as $U,V$. Compute coefficients in ascending powers of $z-c$ for each of $(w,F)=(u,NA(1+bA))$ and $(v,N)$ by

$$
(n+1)H_0w_{n+1}=\sum_{j=0}^n F_ju_{n-j}
-\sum_{j=1}^n H_j(n-j+1)w_{n-j+1}.
$$

Polynomial coefficients outside their degrees are zero. The recurrence is evaluated in exact rational arithmetic. The local solutions are analytic on a neighborhood of $|z-c|\le1/4$. For $-1\le c\le3/2$ one has $|z|\le7/4$, hence $|A|\ge128-2(7/4)-(7/4)^2>121$. Also $P(c)\ge5/8$, $|P'(c)|\le5/6$ and $P''/2=b/3\le1/6$, whence

$$
|P(z)|\ge5/8-5/24-1/96=13/32 .
$$

Thus $|NA(1+bA)/H|\le(15/2)(1/2+1/121)/(13/32)<10$ and $|N/H|\le (15/2)121^{-2}/(13/32)<1/700$. Integration along segments bounds $|u|\le e^{5/2}<16$ and $|v|\le16/2800<1/100$. For steps of modulus at most $1/16$ the geometric tail after degree $n$ is therefore bounded by $M/(3\cdot4^n)$ with $M=16$ for $u$ and $M=1/100$ for $v$.

Starting separately from zero, one side has 24 full steps and the other has 14 full steps and one shorter step. All centers are dyadic. The last negative step is enclosed using the integer square root of $5\cdot2^{384}$. Evaluate each polynomial by interval Horner recursion, then add the symmetric tail enclosure. The composition rule is $(U,V)\mapsto(Uu,V+Uv)$, using the pre-step value of $U$ in both expressions. Each interval operation rounds outwards to the grid $2^{-192}\mathbb Z$. Division uses inversion of a strictly positive interval followed by multiplication. The degree-52 and degree-60 calculations must give overlapping intervals.

The degree-52 interval, rounded outwards to 22 decimal places, gives

$$
0.0167585455661211400006\le\mathcal C(3/2)\le0.0167585455661211400007 .
$$

The plotting program starts at $l$, propagates an affine equation for a rescaled variable and solves for the periodic endpoint. Its floating point values are checked against this certificate. There are no random draws, discarded transients or event-detection steps.

