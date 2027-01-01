# The cubic coefficient with a negative mixed-center first branch and tower

## Original statement

For every $b\in\{1,-1\}$, the coefficient of $q^3$ in $W_{-1,b,-1}(q)$ equals minus one.

## Source or original work

George E. Andrews and Mohamed El Bachraoui, Tripods, Overpartitions, and Parity-Restricted Companions, arXiv version one, December 2026.

## Definitions and assumptions

Use formal series over the integers, with $(u;q)_r=\prod_{j=0}^{r-1}(1-uq^j)$ and the coefficientwise infinite version. All signs are in $\{1,-1\}$. The ordinary family is $F_{a,b,c}=\sum_{m,n\ge0}q^{m+n}/((aq;q)_m(bq;q)_n(cq^{m+n+1};q)_\infty)$. The even and mixed families are obtained by replacing the denominator in this expression by $(aq^2;q^2)_m(bq^2;q^2)_n(cq^{2m+2n+1};q^2)_\infty$ and the numerator by $q^{2m+2n}$ and $q^{m+2n}$, respectively.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 3 Positivity results and conjectures

https://arxiv.org/pdf/2612.50658v1

Paper 6b376f4e30df5a3bf31c32cc / 5 / signed-series

SHA-256: 5a9c25dbbb781473d718f626e6f3c828fde7c845b6d93d72095e119412780059

Section 3, page 10, Theorem 3.5, cubic coefficient

$[q^3]W_{-1,b,-1}(q)=-1$.
