```python
from pathlib import Path
from itertools import combinations
from functools import lru_cache
from collections import Counter
import gzip, time, sys

work = Path("/home/runner/work/_temp/w/mc7_ap5_n26_wyxh1y8u")
assert (work/"search.py").is_file()
src = r'''
from itertools import combinations
from collections import Counter
from functools import lru_cache

# A word is in cyclic order after the degree-five anchor. "X" is the
# seam 26|1. Remove X and rotate there ONLY when testing the blue graph.
def forced(w):
    tail,head = w.split("X")
    s = head+tail
    rot = len(head)
    def cyc(i):
        return (i-rot)%len(s)
    B = [0]*len(s)
    for i,j in combinations(range(len(s)),2):
        a,b = (i,j) if cyc(i)<cyc(j) else (j,i)
        if s[a]>=s[b]:
            B[i] |= 1<<j
            B[j] |= 1<<i
    return B

def threshold_ok(B):
    # Once b is not last in a column, it may not be nonfirst later.
    used = 0
    for j,row in enumerate(B):
        p = row & ((1<<j)-1)
        if p:
            if (p & (p-1)) & used: return False
            used |= p ^ (1<<(p.bit_length()-1))
    return True

def pair_words():
    words=[]
    for A in combinations(range(8),4):
        w = "".join("0" if i in A else "1" for i in range(8))
        if any(w[:i].count("0")<w[:i].count("1") for i in range(1,9)):
            continue
        for cut in range(9):
            u = w[:cut]+"X"+w[cut:]
            if threshold_ok(forced(u)): words.append(u)
    return words

def templates(r):
    ws = pair_words()
    prefixes = sorted({w[:k] for w in ws for k in range(10)})
    ids = {w:i for i,w in enumerate(prefixes)}
    trans = [[ids.get(w+c,-1) for c in "01X"] for w in prefixes]
    ps = list(combinations(range(r),2))
    changes = [[(i,0 if c==a else 1 if c==b else 2) for i,(a,b) in enumerate(ps)
                if c in (a,b,r)] for c in range(r+1)]
    seq = []
    remaining = [4]*r+[1]
    def dfs(state):
        if len(seq)==4*r+1:
            yield "".join("X" if x==r else str(x) for x in seq)
            return
        for c in range(r+1):
            if not remaining[c]: continue
            s = state.copy()
            for i,t in changes[c]:
                j = trans[s[i]][t]
                if j<0: break
                s[i]=j
            else:
                remaining[c]-=1
                seq.append(c)
                yield from dfs(s)
                seq.pop()
                remaining[c]+=1
    yield from dfs([ids[""]]*len(ps))

def red_cycle(B,R,k=7):
    # R[i] is a symmetric bit mask of edges already forced red.
    n=len(B)
    for i in range(n-k+1):
        reach = R[i] & ~((2<<i)-1)
        for t in range(k-2):
            new=0
            while reach:
                low=reach&-reach
                u=low.bit_length()-1
                new |= R[u] & ~((low<<1)-1)
                reach ^= low
            reach=new
        if reach & R[i]: return True
    return False

def core_red_ok(w,B):
    # Add a red-to-core anchor at its original-order position; any
    # nonforced core edge whose blue addition makes AP5 is forced red.
    n=len(B)
    at=len(w.split("X")[1])
    R=[0]*(n+1)
    def red(i,j):
        R[i]|=1<<j
        R[j]|=1<<i
    for i in range(n):
        ii=i+(i>=at)
        red(ii,at)
        for j in range(i+1,n):
            if B[i]>>j&1: continue
            B[i]^=1<<j
            B[j]^=1<<i
            if not threshold_ok(B):
                red(ii,j+(j>=at))
            B[i]^=1<<j
            B[j]^=1<<i
    return not red_cycle([0]*(n+1),R)
'''
(work/"cores.py").write_text(src)
ns={}
exec(compile(src,str(work/"cores.py"),"exec"),ns)
ws=ns["pair_words"]()
print("admissible pair projections by cut:",sorted(Counter(w.index("X") for w in ws).items()),flush=True)
start=time.monotonic()
for r in (3,4,5):
    raw=good=0
    cuts=Counter()
    path=work/f"cores{r}.txt.gz"
    with gzip.open(path,"wt") as out:
        for w in ns["templates"](r):
            raw+=1
            B=ns["forced"](w)
            if not ns["threshold_ok"](B): continue
            good+=1
            cuts[w.index("X")]+=1
            out.write(w+"\n")
    print("r",r,"pairwise",raw,"threshold-feasible globally",good,
          "by cyclic cut",sorted(cuts.items()),"seconds",round(time.monotonic()-start,2),flush=True)
# Time the additional forced-red pruning before committing to a full pass.
checked=0
surv=Counter()
with gzip.open(work/"cores5.txt.gz","rt") as inp:
    for line in inp:
        w=line.strip()
        if ns["core_red_ok"](w,ns["forced"](w)): surv[w.index("X")]+=1
        checked+=1
        if checked>=1000 or time.monotonic()-start>235: break
print("forced-red core check:",checked,"checked,",sum(surv.values()),"survived;",
      "first survivors by cut",sorted(surv.items()),"seconds",round(time.monotonic()-start,2),flush=True)
```
