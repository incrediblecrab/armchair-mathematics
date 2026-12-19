```python
from pathlib import Path
import sys, time, pickle
work=Path("/tmp/marked_seams_6n273p3a")
sys.path.insert(0,str(work))
from seams import *

audit=r'''
def chordmask(k,C):
    return sum(1<<(i*k+j) for i,j in C)

def groups(k,shores,rev):
    g={}
    rp=reversal(k)
    tp=[1<<(k-1-i) for i in range(k)]
    wc={}
    for i,S in enumerate(shores):
        n,B,F=S['D']
        C=chordmask(k,((k-1-y,k-1-x) for x,y in S['C']) if rev else S['C'])
        for w,t,m in S['R']:
            if rev:
                if w not in wc: wc[w]=revbits(w,rp)
                w=wc[w]; t=revbits(t,tp)
            hard=m!=(1<<len(F))-1
            key=n,C,w,t,hard
            if key in g: g[key][0]+=1
            else: g[key]=[1,i,m]
    return [(n,C,w,t,hard,z,i,m) for (n,C,w,t,hard),(z,i,m) in g.items()]

def audit(k,shores):
    g=groups(k,shores,0)
    full=(1<<k)-1
    counts=Counter()
    best={}
    for rev in (0,1):
        gr=groups(k,shores,1) if rev else g
        for n,C,w,t,h,z,i,m in g:
            for N,A,b,u,H,Z,j,M in gr:
                if n+N-k<=14 or C&A or t|u!=full: continue
                x=w&b
                s=x.bit_count()
                cat=int(h)+int(H)
                counts[cat,'tests']+=z*Z
                if s<=1: counts[cat,s]+=z*Z
                if cat not in best or s<best[cat][0]:
                    best[cat]=(s,i,m,j,M,rev,w.bit_count(),b.bit_count(),
                                words(k)[(x&-x).bit_length()-1] if x else None)
                if not x: return counts,best,len(g)
    return counts,best,len(g)
'''
(work/"audit.py").write_text("from seams import *\n"+audit)
exec(audit)
for k in (6,7,8):
    st=time.monotonic()
    shores=[]
    for j in range(1250):
        n=10+j%5
        D=disk(k,n,307000*k+j)
        shores.append(shore(k,D))
    print("k",k,"disk samples",len(shores),"saturated/frontier",
          sum(S['saturated'] for S in shores),sum(len(S['R']) for S in shores),
          "frontier size frequencies",dict(sorted(Counter(len(S['R']) for S in shores).items())),
          flush=True)
    ct,best,ng=audit(k,shores)
    print("groups",ng,"counts (number of non-full representatives, statistic)",dict(ct),
          "best",best,"seconds",round(time.monotonic()-st,2),flush=True)
    (work/f"batch{k}.pkl").write_bytes(pickle.dumps(shores))
    if any(v[0]==0 for v in best.values()): break
```
