#!/usr/bin/env python3
"""A small LRAT checker (RUP hints only), standard library only, written for this folder by Claude Opus 5.5.

Original clauses are numbered 1, 2, ... in file order, as drat-trim numbers them. For each lemma "id lits 0 hints 0" the
negation of the lemma is assigned and every hint, in order, must be unit (extend the assignment) or falsified (conflict,
stop); a hint that is already satisfied, a hint id not in the database, a hint that is neither, or hints that end without
a conflict reject the certificate. RAT hints (negative ids) are rejected. Deletion lines "id d ids 0" remove clauses. The
certificate is accepted only if the empty clause is derived. A strict checker can only reject too much, never accept a
non-refutation: every accepted lemma is implied by unit propagation from clauses already in the database.

  python3 lrat_check.py FORMULA.cnf PROOF.lrat[.gz]
"""
import gzip


def lrat_check(cnf_lines, lrat_lines):
    """cnf_lines, lrat_lines: iterables of text lines. Returns (ok, number of lemmas checked, message)."""
    db = {}
    cid = 0
    for line in cnf_lines:
        if line.startswith("p") or line.startswith("c"):
            continue
        tok = line.split()
        if not tok:
            continue
        lits = [int(x) for x in tok]
        if lits[-1] != 0:
            return False, 0, f"clause {cid + 1} does not end in 0"
        cid += 1
        db[cid] = lits[:-1]
    empty = False
    n = 0
    for line in lrat_lines:
        tok = line.split()
        if not tok:
            continue
        lid = int(tok[0])
        if tok[1] == "d":
            for x in tok[2:-1]:
                db.pop(int(x), None)
            continue
        i = 1
        lits = []
        while tok[i] != "0":
            lits.append(int(tok[i]))
            i += 1
        hints = [int(x) for x in tok[i + 1:-1]]
        if tok[-1] != "0":
            return False, n, f"lemma {lid}: hint list does not end in 0"
        if any(h < 0 for h in hints):
            return False, n, f"lemma {lid}: RAT hint (not supported)"
        assign = {-l for l in lits}  # the set of true literals
        conflict = False
        for h in hints:
            c = db.get(h)
            if c is None:
                return False, n, f"lemma {lid}: hint {h} not in database"
            if any(l in assign for l in c):
                return False, n, f"lemma {lid}: hint {h} satisfied (bad hint)"
            unassigned = [l for l in c if -l not in assign]
            if not unassigned:
                conflict = True
                break
            if len(unassigned) > 1:
                return False, n, f"lemma {lid}: hint {h} not unit"
            assign.add(unassigned[0])
        if not conflict:
            return False, n, f"lemma {lid}: hints do not reach a conflict"
        db[lid] = lits
        n += 1
        if not lits:
            empty = True
    return empty, n, ("empty clause derived" if empty else "empty clause NOT derived")


def open_text(path):
    return gzip.open(path, "rt") if str(path).endswith(".gz") else open(path)


if __name__ == "__main__":
    import sys
    if len(sys.argv) != 3:
        sys.exit("usage: lrat_check.py FORMULA.cnf PROOF.lrat[.gz]")
    with open_text(sys.argv[1]) as f, open_text(sys.argv[2]) as g:
        ok, n, msg = lrat_check(f, g)
    print(f"{'ACCEPTED' if ok else 'REJECTED'}: {n} lemmas checked, {msg}")
    sys.exit(0 if ok else 1)
