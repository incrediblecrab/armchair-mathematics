```python
from pathlib import Path
import sys
work = Path("/home/runner/work/_temp/w/rooted_c6_7jjfa5am")
sys.path.insert(0, str(work))

src = r'''
from search import *
import json
from pathlib import Path
from math import comb

def run(n, seed, mode, seconds=46):
    start = monotonic()
    rng = random.Random(seed)
    root = (0,0,1)
    triples = list(combinations_with_replacement(range(n),3))
    distinct = list(combinations(range(n),3))
    allv = (1<<n)-1
    stats = Counter()
    best = None
    status = "TIMEOUT"
    with Minisat22() as s:
        S = Search(n,seed,s)
        def block_dom(C):
            # For a counterexample some vertex must miss this entire closed triple.
            S.add(*(S.outside(C,r) for r in range(n) if r not in C))
        if mode == "upfront":
            for C in distinct:
                block_dom(C)
            stats["dom_cuts"] = len(distinct)
        while monotonic()-start < seconds:
            s.conf_budget(300)
            ok = s.solve_limited()
            if ok is None:
                stats["conflict_slices"] += 1
                continue
            if not ok:
                status = "EXHAUSTED"
                break
            A = S.graph()
            B = [x | 1<<i for i,x in enumerate(A)]
            reach = 1
            while (new := expansion(reach,B)) != reach:
                reach = new
            assert reach == allv
            stats["models"] += 1
            P = list(islice(paths6(A),96))
            for p in P:
                S.cut_path(p)
            stats["path_cuts"] += len(P)
            stats["with_P6" if P else "P6_free"] += 1
            dom = []
            if not P or mode in ("early","hybrid"):
                dom = [C for C in distinct if B[C[0]]|B[C[1]]|B[C[2]] == allv]
                if not P and not dom:
                    stats["free_no_dom3"] += 1
                if mode != "baseline":
                    selected = rng.sample(dom,min(len(dom),12 if P else 24))
                    for C in selected:
                        block_dom(C)
                    stats["dom_cuts"] += len(selected)
            left,blocked = traps(root,B)
            if not left:
                S.cut_opening(root,blocked)
                if not P:
                    stats["free_root_wins_by_2"] += 1
                continue
            if P and (mode != "hybrid" or dom or stats["models"]%8):
                continue
            game = Game(B)
            F = game.step(game.safe)
            assert int(F[root]) == left
            winners = [C for C in triples if not F[C]]
            if not P:
                stats["free_pass_root"] += 1
                if not dom:
                    stats["free_pass_root_no_dom3"] += 1
                score = (len(dom),len(winners))
                if best is None or score < tuple(best["score"]):
                    best = dict(n=n,seed=seed,score=score,adjacency_masks=A,
                                root_safe_after_two=left,winning_start=winners[0] if winners else None)
            if winners:
                if not P:
                    stats["free_other_wins_by_2"] += 1
                # A non-dominating winning start yields actual conditional trap clauses.
                winners.sort(key=lambda C:int(game.safe[C]).bit_count())
                choices = [winners[0],winners[-1]]
                if mode != "baseline":
                    candidates = [C for C in winners if game.safe[C] and C not in S.starts]
                    choices += rng.sample(candidates,min(3,len(candidates)))
                for C in dict.fromkeys(choices):
                    remain,blocked = traps(C,B)
                    assert not remain
                    S.cut_opening(C,blocked)
                continue
            if P:
                continue
            stats["full_game_solves"] += 1
            while True:
                G = game.step(F)
                if np.array_equal(F,G):
                    break
                F = G
            if all(F[C] for C in triples):
                verify_counterexample(A,F)
                status = "CERTIFIED"
                break
            stats["full_game_cops_win"] += 1
            S.block_graph(A)
        record = dict(n=n,seed=seed,mode=mode,status=status,stats=dict(stats),best=best,
                      openings=len(S.starts),trap_cuts=len(S.addedtraps),
                      conflicts=s.accum_stats()["conflicts"])
    directory = Path(__file__).parent
    with (directory/"runs.jsonl").open("a") as out:
        print(json.dumps(record),file=out)
    print(n,seed,mode,status,round(monotonic()-start,2),dict(stats),
          "best (#dominating distinct triples, #winning two-turn multisets) / multiset count:",
          best["score"] if best else None, "/",comb(n+2,3),flush=True)
    return status

def batch(n):
    for j,mode in enumerate(("baseline","free","early","hybrid","upfront")):
        if run(n,1000*n+j,mode) in ("CERTIFIED","EXHAUSTED"):
            break
'''
(work / "batch_search.py").write_text(src, encoding="ascii")
from batch_search import batch
batch(20)
```
