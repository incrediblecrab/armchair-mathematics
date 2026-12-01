# caiolo-ferroni-hoster blind rediscovery test

Created November 30, 2026.

## Findings (November 30, 2026)

The question: could GPT-6.2 Astra, not knowing the answer, have found the counterexample to Conjecture 7.3 of Caiolo, Ferroni and Hoster (arXiv:2605.28474) that was reported on November 20, 2026? Contamination probes found no recall of the counterexample and no web access. Every attempt ran code only in a network-off GitHub Actions sandbox, and a judge that saw no arm labels marked each answer (`RESULTS.md`).

- With only the Caiolo–Ferroni–Hoster paper (arm B0), 0 of 8 Astra attempts and 0 of 4 Sol attempts found a counterexample. All proved that rank at most four cannot fail, then searched binary, uniform, sparse paving and small projective matroids, where every polynomial stayed real-rooted (smallest discriminant found +420). None used hyperplane coalescence.
- With the Bérczi–Coron–Eur–Li paper (arXiv:2610.17135) added (arm B1), all 4 clean Astra attempts found a rank-five counterexample within 6 or 7 turns, at q = 17 or 19. The q = 19 claim was checked against the published family: its discriminant matches exactly. Both Sol attempts failed.
- The time-frozen pairing test (`harness/frozen.py`, `FROZEN.md`, `FROZEN-NEUTRAL.md`) gave Astra the Caiolo–Ferroni–Hoster paper and all 2,421 math.CO titles and abstracts posted before November 20, 2026, shuffled. Asked for the ten papers most useful for a counterexample, it ranked the Bérczi–Coron–Eur–Li paper first in 20 of 20 calls. Asked with a neutral prompt (most relevant, no hint at what helps), it ranked it first in 19 of 20. The pairing is not hard: only 14 of the 2,421 abstracts mention Chow polynomials.
- So the missing step was retrieval, not ability: a pipeline that first asks which recent papers bear on a conjecture would have paired it with the Bérczi–Coron–Eur–Li paper, and with that paper Astra found the counterexample every time. Limits: small samples (4 to 8 attempts per arm, 14 turns each), one conjecture, and the counterexample family needs q of about 17, so no exhaustive search could reach it without the construction.

## Run

Libraries come from the central environment at `~/.venvs/main`, symlinked here as `.venv`. Nothing to create, nothing to activate:

```sh
.venv/bin/python script.py
```

To add a library for every project at once:

```sh
~/.venvs/main/bin/pip install <package>
```

## Secrets

None in this folder. Pull them from the keychain at run time:

```sh
keychain-env run -- .venv/bin/python script.py
```

## Layout

| path | holds |
|---|---|
| `data/` | inputs, committed only if small and redistributable |
| `out/` | generated artifacts, gitignored |
