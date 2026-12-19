```python
from functools import cache
from itertools import product
from collections import Counter, defaultdict
from pathlib import Path
import tempfile, json
import numpy as np

n = 8
out = Path(tempfile.mkdtemp(prefix="hive8_margin1_"))
V = [(i,j) for i in range(n+1) for j in range(i,n+1)]
vid = {v:k for k,v in enumerate(V)}
opposite = defaultdict(list)

def edge(a,b):
    return tuple(sorted((a,b)))

def triangle(a,b,c):
    for u,v,w in ((a,b,c),(b,c,a),(c,a,b)):
        opposite[edge(u,v)].append(w)

for i in range(n):
    for j in range(i,n):
        triangle((i,j),(i,j+1),(i+1,j+1))
        if j > i:
            triangle((i,j),(i+1,j+1),(i+1,j))

E = sorted(e for e,ws in opposite.items() if len(ws)==2)
assert len(E)==84
eid = {e:k for k,e in enumerate(E)}
slacks = np.zeros((84,len(V)), dtype=np.int16)
for k,(a,b) in enumerate(E):
    c,d = opposite[(a,b)]
    for v,s in ((a,1),(b,1),(c,-1),(d,-1)):
        slacks[k,vid[v]] += s

# Boundary traverses the triangle counterclockwise: lambda, mu, minus nu.
# On a puzzle rhombus, the two 1-edges in that traversal contribute
# h[obtuse]+h[obtuse]-h[acute]-h[acute]. Its short diagonal is labelled 2.
allowed = ((0,0,0),(1,1,1),(0,1,2),(1,2,0),(2,0,1))
@cache
def strips(word):
    L = len(word)
    i = n-L
    res = []
    def walk(s, leftmost, d, top, mask):
        j = i+s
        a,b,c = (i,j),(i,j+1),(i+1,j+1)
        for bot,r,dl in allowed:
            if bot != word[s] or dl != d:
                continue
            m = mask
            for label,u,v in ((bot,a,b),(r,b,c),(d,a,c)):
                if label==2:
                    e = edge(u,v)
                    if e not in eid:
                        break
                    m |= 1<<eid[e]
            else:
                if s==L-1:
                    if r<2:
                        res.append((top,r,leftmost,m))
                else:
                    for dn,t,rr in allowed:
                        if rr==r:
                            walk(s+1,leftmost,dn,top+(t,),m)
    for d in (0,1):
        walk(0,d,d,(),0)
    return res

@cache
def puzzles(word):
    if not word:
        return [(0,0,0)]
    ans = []
    for top,r,d,m in strips(word):
        for J,K,s in puzzles(top):
            ans.append(((J<<1)|r,(K<<1)|d,m|s))
    return ans

def boundaryform(I,J,K):
    f = np.zeros(len(V),dtype=np.int16)
    for s in range(n):
        for mask,a,b,sign in ((I,(0,s),(0,s+1),1),
                              (J,(s,n),(s+1,n),1),
                              (K,(s,s),(s+1,s+1),-1)):
            if (mask>>s)&1:
                f[vid[b]] += sign
                f[vid[a]] -= sign
    return f

rigid = []
total = 0
for I in range(1,255):
    solutions = defaultdict(list)
    for J,K,s in puzzles(tuple((I>>i)&1 for i in range(n))):
        assert I.bit_count()==J.bit_count()==K.bit_count()
        solutions[J,K].append(s)
    for (J,K),ss in solutions.items():
        f = boundaryform(I,J,K)
        for s in ss:
            ids = [k for k in range(84) if s>>k&1]
            assert len(ids)==I.bit_count()*(8-I.bit_count())
            assert np.array_equal(slacks[ids].sum(axis=0),f)
        total += len(ss)
        if len(ss)==1:
            rigid.append((I,J,K,ss[0]))
assert any((I,J,K)==(1,1,1) for I,J,K,_ in rigid)

# Unmatched orbit: use full positive gaps on lambda and nu; mu has only
# positive gaps p=mu1-mu2, q=mu3-mu4. Normalize lambda8=mu8=0.
# Eliminate nu8 by trace, so vec dot (lambda gaps,p,q,nu gaps) = 8*margin.
def coeff(mask,t):
    return 8*(mask & ((1<<t)-1)).bit_count()-t*mask.bit_count()
def form(I,J,K):
    return (tuple(coeff(I,t) for t in range(1,8)) +
            tuple(coeff(J,t) for t in (1,3)) +
            tuple(-coeff(K,t) for t in range(1,8)))

groups = defaultdict(list)
for h in rigid:
    groups[form(*h[:3])].append(h)
# Every coordinate is positive. If another strict Horn margin is strictly
# smaller by componentwise comparison, this margin cannot equal one.
minimal = []
A = np.empty((len(groups),16),dtype=np.int16)
for v in sorted(groups,key=lambda v:(sum(v),v)):
    x = np.array(v,dtype=np.int16)
    if len(minimal) and np.any(np.all(A[:len(minimal)]<=x,axis=1)):
        continue
    A[len(minimal)] = x
    minimal.append(v)
print("Checked puzzle identities:",total,"rigid nontrivial:",len(rigid),
      "by subset size:", sorted(Counter(h[0].bit_count() for h in rigid).items()))
print("Distinct restricted margins:",len(groups),
      "not strictly dominated:",len(minimal),
      "by subset size:",sorted(Counter(groups[v][0][0].bit_count() for v in minimal).items()))
print("Undominated rank-one (I,J,K masks; equivalent identities):",
      [(groups[v][0][:3],len(groups[v])) for v in minimal if groups[v][0][0].bit_count()==1])
np.savez(out/"grid.npz", V=np.array(V), slacks=slacks)
(out/"facets.json").write_text(json.dumps(rigid))
(out/"minimal.json").write_text(json.dumps([(v,groups[v]) for v in minimal]))
print("Reusable exact data:",str(out))
```
