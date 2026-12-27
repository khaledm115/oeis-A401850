# Counting centred equilateral lattice triangles

**Khaled Albasha** · [@khaledm115](https://github.com/khaledm115) · 27 December 2026  
AI-assisted mathematical contribution. OpenAI ChatGPT / Codex developed the argument, formalization and checks at Khaled Albasha's request.

[Lean proof](A401850.lean) · [Verification](Verify.lean) · [All-index formula](Counting.md) · [Numerical check](check.py)

## Result

Let $a(n)$ count unordered sets of three integer vectors in three dimensions. The three vectors sum to zero and each has squared length $2n$. Let $r(n)$ count ordered pairs of integers $(x,y)$ with $x^2+xy+y^2=n$.

For **every positive squarefree integer** $n$,

$$
\boxed{3a(n)=4r(n).}
$$

This proves the squarefree formula conjectured in [OEIS A401850](https://oeis.org/A401850), revision 16, by Mahmoud Elgamal. The count $r(n)$ is [A004016](https://oeis.org/A004016). For instance, $r(7)=12$ gives $a(7)=16$. The restriction matters. At $n=9$ the two counts are $r(9)=6$ and $a(9)=32$.

The theorem `A401850.squarefree_formula` in [A401850.lean](A401850.lean) counts actual three-element sets. Lean also verifies the conversion between sets and ordered pairs. The [supplement](Counting.md) gives a separate mathematical argument for arbitrary positive indices, including the positivity conjecture. The supplement has not been formalized in Lean.

## A short proof

Choose two vertices $u,v$ in order. The third is $-u-v$, so the three length conditions are equivalent to

$$
u\cdot u=v\cdot v=2n,\qquad u\cdot v=-n.
$$

These conditions make the three points distinct for $n>0$. Each triangle gives six ordered pairs.

**The normal has only eight possibilities.** Put $w=u\times v$. The Gram determinant gives $|w|^2=3n^2$. Expanding a two-by-two minor gives, for each coordinate $i$,

$$
w_i^2=(2n-u_i^2)(2n-v_i^2)-(-n-u_iv_i)^2
     = n\big(3n-2(u_i^2+u_iv_i+v_i^2)\big).
$$

Thus $n$ divides $w_i^2$. Squarefreeness implies $n$ divides $w_i$. The three integers $w_i/n$ have squares summing to three, so each is $+1$ or $-1$. Substituting back shows that $(u_1,v_1)$ represents $n$.

**These data determine the pair.** Fix the signs of $w$ and put $x=u_1$, $y=v_1$. Orthogonality and the vector triple product give

$$
w_2 u_2 + w_3 u_3=-w_1 x,\qquad
-w_3 u_2 + w_2 u_3=n(2y+x).
$$

The determinant $w_2^2+w_3^2=2n^2$ is positive. The corresponding equations for $v$ have right sides $-w_1 y$ and $-n(2x+y)$. Hence there is at most one pair for each choice.

**All eight choices occur.** For a representation $(x,y)$ set $z=-x-y$. Begin with $u=(x,y,z)$ and $v=(y,z,x)$. They meet the length and dot product conditions and have normal $(-n,-n,-n)$. Negating the second or third coordinate in both vectors changes exactly the other two signs of the normal. This realizes all four patterns of negative sign product. Exchanging the second and third coordinates in both vectors reverses that product, giving the other four. These operations preserve the first coordinates.

There are therefore $8r(n)$ ordered pairs and $6a(n)=8r(n)$, as required.

## Reproduce the verification

With Lean and Mathlib v4.33.1, from this directory run

```sh
lake update
lake exe cache get
lake build A401850
lake env lean Verify.lean
python3 check.py 1000
```

The formal proof was compiled locally with Lean 4.33.1 and Mathlib. The axiom report for the main theorem lists only `propext`, `Classical.choice` and `Quot.sound`. The independent Python enumeration uses lexicographic order to count each set once. It checked the general formula up to 1,000 and the squarefree identity at all 608 eligible indices in that interval.

## Scope and related work

- [Mahmoud Elgamal, OEIS A401850](https://github.com/oeis/oeisdata/blob/main/seq/A401/A401850.seq) records the conjectures. Michael Somos describes the binary quadratic form in [A004016](https://oeis.org/A004016).
- [Eugen J. Ionascu (2007)](https://arxiv.org/abs/math/0608068) studied admissible lengths. [Ray Chandler and Eugen J. Ionascu (2008)](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/INTEGERS/papers/i19/i19.pdf) classified integer equilateral triangles in three dimensions. Their work provides an earlier route to these counts. From an ordered pair here, the triangle with vertices $0,u,-v$ has squared side length $2n$.
- [Yigit Efe Oktar](https://github.com/yigitefeoktar/lean-verified-conjectures/blob/75312f6e1c67d67851d794c443418d7e481af073/proofs/A401850.md) previously proved divisibility by eight. The squarefree identity above uses a direct coordinate bijection.

This is an independent public proof and formalization. No claim of historical priority, peer review or endorsement by OEIS is made.
