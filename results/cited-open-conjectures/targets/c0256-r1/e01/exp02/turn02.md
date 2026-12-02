REPORT:

**No counterexample in the order-256 symmetry class with 84 odd residues.** Across all 44 odd masks, the single-orbit exclusions alone leave at most 76 even residues, one short of the 77 needed.

| Forced doubling pair | Odd masks tested | Largest surviving even-residue count | Masks reaching 77 |
|---|---:|---:|---:|
| \(2,4\) | 12 | 72 | 0 |
| \(4,8\) | 32 | 76 | 0 |

For each odd set \(O\), I excluded an even sign orbit \(\{\pm e\}\) if adding it to \(O\cup\{\pm x,\pm2x\}\) produced a cube, testing all generators including repeats. I also excluded it if \(H_e=O\cap(O-e)\) had more than 64 elements. This second exclusion is exact for any proposed even completion \(E\) of size greater than 64: among the 128 evens there must be \(b,b+e\in E\), and among the 128 odds there must then be \(c,c+b\in H_e\). Thus \(e,b,c\) generate a cube.

The counts in the table are **upper bounds, not attained completion sizes**. They rule out both normalized branches without needing the additional pair-conflict matching. This hypothesis is exhausted; the computation does not settle the conjecture for unrestricted sets.
