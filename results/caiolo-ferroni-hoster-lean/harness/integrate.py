#!/usr/bin/env python3
"""Stage 4: extend the accepted stage files into one end-to-end Lean theorem about the counterexample.

  python3 -I harness/integrate.py [--agents N] [--tries T] run

Each GPT-6.2 Astra formalizer sees every accepted stage-1, stage-2 and stage-3 file (runs/*/ACCEPTED.lean), the same sources as harness/formalize.py, and one goal below, and loops write -> compile on lean-sandbox.yml -> revise. A file is accepted only if it compiles, has no sorry, uses only propext, Classical.choice and Quot.sound, AND declares the required theorem name. Whether that theorem states what it claims is checked by a person afterwards. Outputs runs/<goal>-a<k>/.
"""
import concurrent.futures as cf
import re
import sys
import uuid
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import formalize as F  # noqa: E402

GOALS = {
    "s7-final": ("Final file. Join the accepted s6-roots file that uses Mathlib's `Matroid` (s6-roots-a5) with an accepted s6-definition file into ONE file over the same types, proving: there is a matroid `M : Matroid` (Mathlib) on a finite ground set over ZMod 17 and GaloisField 17 4, of rank 5, and a complex number z with z.im != 0 that is a root of the paper's dual Chow polynomial of the lattice of flats of M, where 'the paper's dual Chow polynomial' is the definition built from the incidence algebra in the s6-definition file (not the recursion). State the theorem with the paper definition appearing explicitly in its type.", "caiolo_ferroni_hoster_7_3_false"),
    "s6-definition": ("Close the definitional gap found by the audit (runs/definition-audit.md): define in Lean the paper's construction of the dual Chow polynomial exactly as in its Definitions 2.8 and 3.1 (incidence algebra of the poset, zeta and Mobius functions, the characteristic kernel chi = mu * zeta^rev, the dual kernel (kappa^rev)^sgn, and the Chow function H*_P as the paper defines it), and prove that it equals the `dualChow` used in the accepted s5-final file, at least for every finite bounded graded poset (in particular every lattice of flats of a matroid).", "dualChow_eq_paper_def"),
    "s6-roots": ("Close the root gap: prove that if H*(x) = (1+x)^d * G(x/(1+x)^2) with G a quadratic with positive coefficients and negative discriminant, then H* has a root z in C with z.im != 0. Then combine with the accepted s5-final file to prove the negation of Conjecture 7.3: there is a matroid M (over ZMod 17 and GaloisField 17 4, of rank 5) whose dual Chow polynomial, as in that file, has a complex root that is not real.", "conjecture_7_3_false"),
    "s5-final": ("Final integration. Combine an accepted s4-matroid file (a Mathlib `Matroid` whose flats are order-isomorphic to the stage-3 lattice) with the accepted s4-end-to-end file (the dual Chow polynomial of that lattice at q = 17 has gamma discriminant < 0) into ONE file over the same types, proving: there is a matroid `M : Matroid (Ground (ZMod 17) (GaloisField 17 4))` of rank 5 such that the dual Chow polynomial of the lattice of flats of M, defined as in stage 2 via an order isomorphism to M's flats, has negative gamma discriminant. Reuse the accepted code; make the types line up.", "caiolo_ferroni_hoster_conjecture_false"),
    "s4-flags": ("Extend the stage-3 development to the complete flag counts of the counterexample family that the verifier uses (every strictly increasing rank sequence in rank five), proved for every prime power q, and state them as theorems matching the closed forms in the stage-1 file.", "family_flag_counts"),
    "s4-matroid": ("Prove that the stage-3 family is a matroid in Mathlib's sense (construct a `Matroid` on the ground set, or prove its closed sets are exactly the flats of one), of rank five, whose lattice of flats is the one whose flags stage 3 counts.", "family_is_matroid"),
    "s4-end-to-end": ("Prove one theorem that ties everything together: for the stage-3 family at q = 17 (a field with 17 elements and its degree-4 extension), the gamma coefficients of the dual Chow polynomial of its lattice of flats, defined as in stage 2 from its actual flag counts, have negative discriminant. Use stage-2 definitions and stage-3 counts; do not just restate stage 1's closed forms as definitions. If the full statement is out of reach, prove the largest honest part and state exactly what remains in a comment.", "dualChow_counterexample_q17"),
}


def run_goal(goal, k, tries):
    text, name = GOALS[goal]
    d = F.TOP / "runs" / f"{goal}-a{k}"
    d.mkdir(parents=True, exist_ok=True)
    accepted_files = "\n\n".join(f"===== ACCEPTED {p.parent.name}.lean =====\n{p.read_text()}" for p in sorted((F.TOP / "runs").glob("s[123456]-*/ACCEPTED.lean")))
    ctx = "\n\n".join(f"===== {f.name} =====\n{f.read_text(errors='replace')[:250000]}" for f in sorted((F.TOP / "inputs").glob("*")) if f.is_file())
    history = ""
    for t in range(1, tries + 1):
        reply = F.ask(f"""You write Lean 4 against Mathlib (Lean v4.33.1, Mathlib 0df444a360ea). Goal:

{text}

The file must declare a theorem named `{name}`. Write ONE complete Lean file starting with `import Mathlib`, with no `sorry`, ending with `#print axioms {name}` (and for other main theorems). You may copy and adapt code from the accepted files below. It is compiled with `lake env lean`, networking off; you will see the compiler output. Reply with the file in one ```lean fenced block, then one line on what is proved.

===== ACCEPTED STAGE FILES =====
{accepted_files[:600000]}

===== SOURCES =====
{ctx}

===== YOUR EARLIER ATTEMPTS AND COMPILER OUTPUT =====
{history[-200000:] or "(none)"}""", d / f"try{t:02d}.md")
        m = re.search(r"```lean\n(.*?)```", reply or "", re.S)
        if not m:
            history += f"\n\n--- try {t}: no lean block ---"
            continue
        code = m.group(1)
        (d / f"try{t:02d}.lean").write_text(code)
        out = F.compile_lean(code, f"cfh-{goal}-a{k}-t{t:02d}-{uuid.uuid4().hex[:6]}")
        (d / f"try{t:02d}.out.txt").write_text(out)
        if F.accepted(code, out) and re.search(rf"\btheorem\s+{re.escape(name)}\b", code):
            (d / "ACCEPTED.lean").write_text(code)
            return goal, k, t, True
        history += f"\n\n--- try {t} file ---\n{code[-40000:]}\n--- compiler output ---\n{out[-15000:]}"
    return goal, k, tries, False


def main(argv):
    n = int(argv[argv.index("--agents") + 1]) if "--agents" in argv else 6
    tries = int(argv[argv.index("--tries") + 1]) if "--tries" in argv else 16
    only = [a for a in argv if a in GOALS]
    jobs = [(g, k) for g in (only or GOALS) for k in range(1, n + 1)]
    with cf.ThreadPoolExecutor(len(jobs)) as pool:
        for r in pool.map(lambda j: run_goal(j[0], j[1], tries), jobs):
            print(*r, flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
