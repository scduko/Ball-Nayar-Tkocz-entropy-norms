# The Ball–Nayar–Tkocz conjecture on entropy norms

This is a Lean 4 formalization of Scott Duke Kominers’s *The Ball–Nayar–Tkocz conjecture on entropy norms*. [Paper (Hexagon 2612.01485v1)](https://hexagonmath.org/2612.01485v1)

If $(Z,Y)$ has a centrally symmetric log-concave density on the plane, then its Shannon differential entropy satisfies

$$
e^{h(Z+Y)} \le e^{h(Z)} + e^{h(Y)}.
$$

More generally, suppose $X$ has a centrally symmetric log-concave density on $\mathbb R^n$. For every $0<q\le\infty$, the function $v\mapsto\exp h_q(\langle v,X\rangle)$, assigned the value zero at the origin, is a norm. Here $h_q$ is Rényi entropy, with Shannon entropy at $q=1$.

## Results

| Paper | Result | Lean entry point |
| --- | --- | --- |
| Theorem 1.1 | For finite positive $q$, the triangle deficit dominates an explicit positive multiple of the standard-deviation deficit. Equality in the triangle inequality occurs exactly when one vector is zero or the vectors are positive multiples of each other. | [Planar conjecture](BNT/Main.lean) · [norm and deficit](BNT/HigherDim.lean) |
| Theorem 1.2 | The best constant has order $q/(1+q)^3$, also for uniform laws on symmetric convex bodies in dimensions $n\ge3$. For planar uniform laws the order is $q/(1+q)^2$, and the square attains the optimal constant. | [Optimal order](BNT/OptimalOrder.lean) |
| Theorem 8.1 | The exact planar uniform constant is the minimum of $\Gamma_q$ on $[0,1]$. For $q\ge 1/2$ it equals $2\sqrt3\,q/(1+q)^2$. | [Square calculation](BNT/Square/Defs.lean) · [exact constant](BNT/OptimalOrder.lean) |
| Theorem 1.3 | The $s$-cross-section body of a centrally symmetric convex body is strictly convex for every $s>-1$, including the geometric-mean case $s=0$. | [Section volumes and entropy balls](BNT/CrossSection.lean) |

[Start with the paper-to-Lean guide](docs/paper-to-lean.md) for the proof and the examples. Some supporting lemmas use a narrower class of regularized pairs than the paper. The [statements and scope](docs/statements-and-scope.md) give the precise hypotheses and the endpoint results.

## Build

With Lean installed through elan, run these commands from the repository root.

```sh
lake exe cache get
lake build BNT
```

Use `import BNT` to access the results, including `BNT.bnt_conjecture`. The [verification guide](docs/verification.md) explains how to reproduce the axiom audit, kernel replay, and independent type check.
