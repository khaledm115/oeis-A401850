# A counting formula for every positive index

Supplement to [the Lean-verified squarefree formula](README.md) · Khaled Albasha · AI-assisted · 27 December 2026

This supplement is a mathematical proof on paper. Only the squarefree formula in the main file has been machine-checked. The lattice description is closely related to [Chandler and Ionascu's classification](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/INTEGERS/papers/i19/i19.pdf).

Let $H(d)$ be half the number of primitive vectors $h$ in $\mathbb Z^3$ of squared length $3d^2$. A primitive vector has coordinates of greatest common divisor one. Dividing by two counts a normal and its negative once. Write $r(m)$ for the number of integer representations $x^2+xy+y^2=m$.

For all $n\ge1$,

$$
3a(n)=\sum_{d^2\mid n} H(d)\,r(n/d^2).
$$

## The possible planes

Take any triangle counted by $a(n)$. Its vertices $u,v,-u-v$ satisfy $u\cdot v=-n$, so $|u\times v|^2=3n^2$. Write $u\times v=g h$ with $g>0$ and $h$ primitive. Since $g^2$ divides $3n^2$, comparing prime exponents gives $g\mid n$, including at the prime three. Thus $|h|^2=3d^2$ with $d=n/g$.

If $d$ were even, reduction modulo four would force all three coordinates of $h$ to be even. Thus $d$ is odd, and the same reduction makes all three coordinates odd.

## Which vertices work in one plane?

Fix one normal $h$ and put $L=\{u\in\mathbb Z^3:h\cdot u=0\}$. This plane lattice has fundamental area $|h|=\sqrt3 d$. Indeed, choose an integer vector $t$ with $h\cdot t=1$. A basis of $L$ together with $t$ is a basis of the ambient integer lattice, and the height of $t$ above the plane is $1/|h|$.

A rotation by 120 degrees in the plane sends $u$ to

$$
R u=\frac{-u+(h\times u)/d}{2}.
$$

The result is integral exactly when $h\times u$ vanishes modulo $d$. For sufficiency, all components of $h$ are odd and the coordinates of $u$ sum to an even integer. Thus $h\times u$ agrees with $u$ modulo two, and division by odd $d$ preserves this agreement.

Let $M$ be the sublattice of $L$ satisfying this congruence. It is stable under $R$ because $R^2u=-u-Ru$. Its index in $L$ is $d$. To see this, reduce modulo $d$. The image of $L$ has $d^2$ elements since $L$ has rank two and $L\cap d\mathbb Z^3=dL$. The congruence $h\times u=0$ modulo $d$ is equivalent to $u=(t\cdot u)h$ modulo $d$ by taking the cross product with $t$. All $d$ multiples of $h$ are distinct modulo $d$ by $t\cdot h=1$. They all occur in the image since $h-3d^2t\in L$. This proves the index assertion.

## Counting in the plane

The fundamental area of $M$ is $\sqrt3 d^2$. Take a shortest nonzero vector $b$ in $M$. Then $b$ and $-Rb$ have the same length and make a 60-degree angle. They form a basis. Otherwise a vector outside their integer span could be reduced by subtracting integer combinations to coefficients $s,t'$ of absolute value at most one half. Its squared length would be at most $3|b|^2/4$, contradicting minimality.

Comparing fundamental areas gives $|b|^2=2d^2$. Therefore the squared lengths on $M$ are $2d^2(x^2+xy+y^2)$. There are no vertices of squared length $2n$ unless $d^2\mid n$. When it divides, there are $r(n/d^2)$ such vertices. Each orbit under $R$ consists of the three vertices of a unique triangle. Replacing $h$ by $-h$ reverses the orbit without changing the triangle. Summing over planes proves the formula.

## Consequences

- Since $H(1)=4$, the formula reduces to the stated identity for squarefree indices.
- A triangle exists exactly when $n=x^2+xy+y^2$ for some integers $x,y$. Indeed a representation of $n/d^2$ scales by $d$ to a representation of $n$, and the converse uses the term $d=1$. This settles the positivity question in [A401850](https://oeis.org/A401850) using [A003136](https://oeis.org/A003136).
- At $n=9$, $H(1)=4$ and $H(3)=12$. The normals for $d=3$ come from the permutations and signs of $(5,1,1)$, with opposite signs identified. Thus $3a(9)=4\cdot6+12\cdot6=96$.
