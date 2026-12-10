# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Barker's generating function for Hardin's three-column eight-colour arrays (OEIS A233197)

## Original statement

    With the array count $a(n)$ defined below, prove Barker's empirical ordinary generating function
    $$\sum_{n\ge 1}a(n)x^n=\frac{x(3-156x+2016x^2-7168x^3)}{(1-8x)(1-56x+512x^2)}.$$
    Equivalently, in $\mathbb{Z}[[x]]$,
    $$(1-8x)(1-56x+512x^2)\sum_{n\ge 0}a(n)x^n=x(3-156x+2016x^2-7168x^3),$$
    where $a(0)=0$. The denominator has constant coefficient one. In particular, the identity implies the other empirical formula in the same entry,
    $$a(n)=64a(n-1)-960a(n-2)+4096a(n-3)\qquad(n>4).$$

## Source or original work

    R. H. Hardin, OEIS A233197 (5 December 2013), NAME, OFFSET and FORMULA. Colin Barker, empirical generating function, FORMULA, 10 October 2018.

## Definitions and assumptions

    For each positive integer $n$, let $a(n)$ count functions $c:\{0,\ldots,n-1\}\times\{0,1,2\}\to\{0,\ldots,7\}$ satisfying the following conditions.
    
    - $c(0,0)=0$.
    - Whenever both cells are in the array, horizontal bonds $(i,j)\text{--}(i,j+1)$, vertical bonds $(i,j)\text{--}(i+1,j)$ and antidiagonal bonds $(i,j+1)\text{--}(i+1,j)$ must join two unequal colours whose ordinary integer sum is different from $7$.
    - In strict row-major order (increasing $3i+j$), each occurrence of any of $2,3,4,5,6$ requires a strictly earlier occurrence of $1$, each occurrence of any of $3,4,5$ requires a strictly earlier occurrence of $2$, and each occurrence of $4$ requires a strictly earlier occurrence of $3$. Colours may be absent.
    
    The OEIS offset is $1$. Extend the count by $a(0)=0$ and view its values as integers in the formal power series.
