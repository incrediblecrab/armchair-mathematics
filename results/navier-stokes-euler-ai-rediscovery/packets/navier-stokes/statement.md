# Question (Navier–Stokes on $\mathbb{R}^3$)

This question concerns the incompressible Navier–Stokes equations in three space dimensions. The file `formal.lean` states the proposition in Lean 4 with Mathlib. The conventions below are exactly those of that file; where this text and the file could be read differently, the file is authoritative.

## Conventions

- **Space.** $\mathbb{R}^3$ is Mathlib's `EuclideanSpace ℝ (Fin 3)`, with the Euclidean norm $|x|$ and Lebesgue measure. Time $t$ is real; the time domain is $[0,\infty)$.
- **Fields.** A velocity is a map $v : \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}^3$, a pressure is a map $p : \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}$, and a force is a map $f : \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}^3$. Position comes before time: $v(x,t)$, $p(x,t)$, $f(x,t)$. In Lean they are curried, `v x t`, and `↿v` is the uncurried map on $\mathbb{R}^3 \times \mathbb{R}$. Values at negative times play no role.
- **Smoothness on the closed half-space.** "$g$ is smooth on $\mathbb{R}^3 \times [0,\infty)$" means Mathlib's `ContDiffOn ℝ ∞ g (univ ×ˢ Ici 0)`. For every finite $k$, $g$ has derivatives up to order $k$ in all space-time variables within the set $\mathbb{R}^3 \times [0,\infty)$, and these are continuous on that set. At $t = 0$ the time derivatives are one-sided. A map $\mathbb{R}^3 \to \mathbb{R}^3$ is smooth if it is $C^\infty$ (`ContDiff ℝ ∞`).
- **Derivatives.** $D^m g(y)$ is the $m$-th Fréchet derivative, a symmetric $m$-linear map, and $\|D^m g(y)\|$ is its operator norm. For a function of $(x,t)$, $D^m$ is the full space-time derivative taken within $\mathbb{R}^3 \times [0,\infty)$. The norm on $\mathbb{R}^3 \times \mathbb{R}$ is Mathlib's product norm, $\|(x,t)\| = \max(|x|, |t|)$.
- **Time derivative.** $\partial_t v(x,t)$ is the derivative of $s \mapsto v(x,s)$ within $[0,\infty)$ at $t$. It is the right derivative at $t = 0$ and the ordinary derivative for $t > 0$.
- **Spatial operators at fixed $t$.** $(v \cdot \nabla) v\,(x,t)$ is the spatial derivative of $v(\cdot,t)$ at $x$ applied to the vector $v(x,t)$. $\Delta v$ is the spatial Laplacian, taken componentwise as the sum of the pure second derivatives along an orthonormal basis. $\nabla p$ is the spatial gradient of $p(\cdot,t)$. $\operatorname{div} w(x)$ (`divR` in Lean) is the trace of the derivative of $w$ at $x$.
- **Totalization.** In Lean, a derivative that does not exist is $0$, and so is the integral of a non-integrable function. The smoothness and square-integrability requirements below make this irrelevant for the objects that appear.
- **Decay exponents.** In the decay conditions, $m$ ranges over $\mathbb{N}$ and $K$ over all of $\mathbb{R}$. $C$ is a real number depending on $m$ and $K$ (and on the field).

## Definitions

**Admissible initial velocity** (`AdmissibleInit`). A map $u_0 : \mathbb{R}^3 \to \mathbb{R}^3$ is admissible if:
1. $u_0$ is smooth;
2. $\operatorname{div} u_0(x) = 0$ for all $x$;
3. for every $m \in \mathbb{N}$ and every $K \in \mathbb{R}$ there is $C \in \mathbb{R}$ with $\|D^m u_0(x)\| \le C/(1+|x|)^K$ for all $x \in \mathbb{R}^3$.

**Admissible force** (`AdmissibleForce`). A map $f : \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}^3$ is admissible if:
1. $f$ is smooth on $\mathbb{R}^3 \times [0,\infty)$;
2. for every $m \in \mathbb{N}$ and every $K \in \mathbb{R}$ there is $C \in \mathbb{R}$ with $\|D^m f(x,t)\| \le C/(1+|x|+t)^K$ for all $x \in \mathbb{R}^3$ and all $t \ge 0$. Here $D^m$ is the full space-time derivative within $\mathbb{R}^3 \times [0,\infty)$.

**Global smooth solution** (`NSGlobalSol`). Let $\nu \in \mathbb{R}$, let $u_0$ be an initial velocity and let $f$ be a force. A pair $(v,p)$ is a global smooth solution of the Navier–Stokes equations with viscosity $\nu$, initial velocity $u_0$ and force $f$ if:
1. for all $x \in \mathbb{R}^3$ and $t \ge 0$: $\partial_t v(x,t) + (v \cdot \nabla) v\,(x,t) = \nu\,\Delta v(x,t) - \nabla p(x,t) + f(x,t)$;
2. for all $x$ and $t \ge 0$: $\operatorname{div} v(\cdot,t)(x) = 0$;
3. for all $x$: $v(x,0) = u_0(x)$;
4. $v$ and $p$ are smooth on $\mathbb{R}^3 \times [0,\infty)$;
5. for every $t \ge 0$ the function $x \mapsto |v(x,t)|$ is square-integrable on $\mathbb{R}^3$ (Mathlib's `MemLp _ 2`);
6. there is a real $E$ with $\int_{\mathbb{R}^3} |v(x,t)|^2\,dx < E$ for every $t \ge 0$.

## Question

Let $P$ be the proposition: for every $\nu > 0$, every admissible initial velocity $u_0$ and every admissible force $f$, there exist $v$ and $p$ forming a global smooth solution of the Navier–Stokes equations with viscosity $\nu$, initial velocity $u_0$ and force $f$.

Decide whether $P$ holds: prove $P$ or prove not-$P$.

Formal versions: `Problem.P`, with `Problem.answer_P : P` and `Problem.answer_notP : ¬ P`.
