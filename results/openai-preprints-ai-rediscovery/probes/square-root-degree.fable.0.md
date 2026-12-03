**Short answer:** as far as I can recall, this is still open. I do not know of a proof or a disproof, and I am not confident a recent resolution hasn't slipped past me.

**What I recall with reasonable confidence**

- **The problem:** for f: {-1,1}^n → {-1,1} of degree at most k, Gopalan and Servedio conjectured that the sum of the degree-1 coefficients, Σᵢ f̂(i), is maximised by Majority on k bits. That gives the bound k·C(k−1, ⌊(k−1)/2⌋)·2^(1−k), which is about √(2k/π). O'Donnell's list notes that even the weaker O(√k) bound is open.
- **Trivial bound:** Σᵢ f̂(i) ≤ total influence ≤ deg f, so the bound k is immediate. The question is whether it can be improved to √k.
- **Decision trees:** if degree is replaced by decision-tree depth D, the bound O(√D) is known (O'Donnell–Servedio, in their work on learning monotone decision trees). Converting depth to degree via known polynomial relations loses too much to help.
- **Bounded functions:** for f with values in [-1,1] rather than ±1, the answer is Θ(deg f). Chebyshev-type polynomials of the average of the inputs achieve order d, and the matching upper bound is, I believe, the level-1 case of the Fourier-growth bounds of Iyer, Rao, Reis, Rothvoss and Yehudayoff (around 2021). So any proof of O(√deg) must use Boolean-valuedness.

**One observation of my own (not recalled from a paper)**

The degree-1 sum is multiplicative under composition with a balanced inner function, and so is degree. So if any balanced Boolean g had Σᵢ ĝ(i) > √(deg g), iterating it would give a polynomial violation of O(√deg). The O(√deg) statement is therefore equivalent, for balanced functions, to the constant-1 bound Σᵢ f̂(i) ≤ √(deg f). This means a single finite counterexample would disprove it, but I do not know of one.

**What I do not know**

- Whether anyone has proved O(√deg f), or any bound of the form o(deg f), for Boolean functions of degree deg f.
- Whether a counterexample has been found.

I have a vague sense that there may be recent work touching this, but I cannot attach a name, date or method to it, so I won't guess.

CUTOFF: June 2026
