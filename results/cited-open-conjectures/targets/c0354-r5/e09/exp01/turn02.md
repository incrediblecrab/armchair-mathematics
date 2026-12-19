```python
from pathlib import Path
import sys, time
work = Path("/tmp/slack10-5f2zyapn")
sys.path.insert(0, str(work))

src = r'''
from pathlib import Path
from math import comb
from collections import Counter
import gzip, json, pickle, time
import numpy as np
import engine as e

WORK=Path(__file__).parent
S=e.Space(5,5)
ORDER=(2,3,1,4,0,5)
PAIRS=[(p,q) for p in range(2,179) for q in range(p,357-p)]
W=np.array([[comb(p,u)*comb(q,c) for u,c in e.GROUP] for p,q in PAIRS],dtype=np.int64)
M=np.array([max(e.products(p,q)) for p,q in PAIRS],dtype=np.int64)
ROOT_VEC=S.unitvector(S.all)
OPEN=np.flatnonzero(W@ROOT_VEC>M)
assert len(OPEN)==1181

def rawvec(A):
    return [(g&A).bit_count() for g in S.group]

def tree():
    leaves=[]
    stat=Counter()
    root_ranks=[]
    start=time.monotonic()
    with gzip.open(WORK/"shared-tree.jsonl.gz","wt") as log:
        def rec(path,A,E,ids):
            if not len(ids):
                return
            rv=rawvec(A)
            bad=ids[W[ids]@rv>M[ids]]
            stat["raw_closed_branch_pairs"]+=len(ids)-len(bad)
            uv=None
            if len(bad):
                uv=S.unitvector(A)
                assert all(a<=b for a,b in zip(uv,rv))
                rem=bad[W[bad]@uv>M[bad]]
                stat["unit_closed_branch_pairs"]+=len(bad)-len(rem)
            else:
                rem=bad
            log.write(json.dumps([path,rv,uv,len(ids),len(rem)],separators=(",",":"))+"\n")
            stat["nodes"]+=1
            if not len(rem):
                return
            if E==63:
                leaves.append((path,A,rem.astype(np.int32)))
                return
            i=next(i for i in ORDER if not E>>i&1)
            for j,g in enumerate(S.gate[i]):
                k=len(leaves)
                if g>=0 and A>>g&1:
                    rec(path+((i,j),),A&~S.ad[g],E|S.esc[g],rem)
                A &= ~S.out[i][j]
                if not path:
                    sub=leaves[k:]
                    ids1={int(t) for _,_,b in sub for t in b}
                    z=(j,len(sub),sum(len(b) for _,_,b in sub),len(ids1))
                    root_ranks.append(z)
                    print("root offset, remaining leaves, branch-pairs, distinct pairs",z,flush=True)
        rec((),S.all,0,OPEN)
    with gzip.open(WORK/"shared-open.pkl.gz","wb") as f:
        pickle.dump(leaves,f,protocol=5)
    times=Counter(int(t) for _,_,b in leaves for t in b)
    print("tree statistics",dict(stat),"seconds",round(time.monotonic()-start,2))
    print("uncertified pairs",len(times),"of",len(PAIRS),
          "remaining distinct available-type masks",len({A for _,A,_ in leaves}),
          "largest remaining N",max((sum(PAIRS[t]) for t in times),default=None),
          "largest remaining q",max((PAIRS[t][1] for t in times),default=None))
    print("most residual branches",[(PAIRS[t],v) for t,v in times.most_common(12)])
    if len(times)<=120:
        print("all unresolved",sorted(PAIRS[t] for t in times))
    print("first residual leaf",next(((p,A.bit_count(),len(b),[PAIRS[t] for t in b[:8]])
                                        for p,A,b in leaves),None))
'''
(work/"shared.py").write_text(src)
import shared
shared.tree()
```
