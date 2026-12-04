```python
import os,json,itertools
from collections import Counter
from functools import lru_cache
import numpy as np

path="/tmp/nice56-vhcqwrhi"
R,B,pairs=json.load(open(os.path.join(path,"profiles.json")))
def bits(g):
    return [i for i in range(g.bit_length()) if (g>>i)&1]

@lru_cache(None)
def autos(n,par,gr):
    ans=[]
    for p in itertools.permutations(range(n)):
        def tr(g): return sum(1<<p[i] for i in bits(g))
        if set(map(tr,par))!=set(par): continue
        dest=list(map(tr,gr))
        if set(dest)!=set(gr): continue
        ans.append((p,tuple(dest.index(x) for x in gr)))
    return ans

def act(t,inv,p):
    return tuple(p[t[j]] for j in inv)

def assign(groups,avail,capacity):
    n=len(avail)
    order=sorted(range(len(groups)),key=lambda j:-groups[j].bit_count())
    t=[-1]*len(groups)
    def rec(k,missing):
        if missing.bit_count()>len(order)-k: return
        if k==len(order):
            yield tuple(t)
            return
        j=order[k]; g=groups[j]; sz=g.bit_count()
        for h in range(n):
            if (avail[h]&g)!=g or capacity[h]<sz: continue
            t[j]=h; avail[h]^=g; capacity[h]-=sz
            yield from rec(k+1,missing&~(1<<h))
            avail[h]^=g; capacity[h]+=sz
    yield from rec(0,(1<<n)-1)

subs=np.arange(4096,dtype=np.int16)
pc=np.array([i.bit_count() for i in range(4096)],dtype=np.int16)
loss=np.array([0 if j<3 else j*(j-1)//2+j-3 for j in range(13)],dtype=np.int16)
budget=pc*(pc-1)//2-3
@lru_cache(None)
def penalties(p):
    return loss[pc[subs&p]], ((subs&p)==subs)
def badsubset(pts):
    left=budget.copy(); nonpencil=pc>=3
    for p in pts:
        if p.bit_count()<3: continue
        lossvec,pencil=penalties(p)
        left-=lossvec
        nonpencil=nonpencil & ~pencil
    bad=np.flatnonzero(nonpencil&(left<0))
    return min(map(int,bad),key=lambda s:(s.bit_count(),s)) if len(bad) else 0

summary=Counter(); killed=Counter(); survivors=[]; example=None; records=[]
for ri,bi in pairs:
    rp,rg=map(tuple,R[ri]); bp,bg=map(tuple,B[bi])
    ra=autos(5,rp,rg); ba=autos(6,bp,bg)
    ac=[5-sum((g>>i)&1 for g in bg) for i in range(6)]
    seen=set(); local=Counter()
    for a in assign(rg,[31]*6,ac.copy()):
        if a in seen: continue
        stab=[]
        for pr,ir in ra:
            for pb,ib in ba:
                y=act(a,ir,pb); seen.add(y)
                if y==a: stab.append((pr,ib))
        local["partial_orbits"]+=1
        avail=[63]*5
        for g,h in zip(rg,a):
            for i in bits(g): avail[i]&=~(1<<h)
        seen_b=set()
        for b in assign(bg,avail.copy(),[v.bit_count() for v in avail]):
            if b in seen_b: continue
            orb={act(b,ib,pr) for pr,ib in stab}
            seen_b.update(orb)
            local["complete_orbits"]+=1
            local["assignments_fixed_profiles"]+=len(ra)*len(ba)//len(stab)*len(orb)
            pts=[2048|p for p in rp]+[2048|(p<<5) for p in bp]
            pts += [g|(1<<(5+h)) for g,h in zip(rg,a)]
            pts += [(g<<5)|(1<<h) for g,h in zip(bg,b)]
            for i in range(5):
                for h in range(6):
                    q=(1<<i)|(1<<(5+h))
                    if not any((p&q)==q for p in pts): pts.append(q)
            assert all(sum((p&q)==q for p in pts)==1 for q in
                       ((1<<i)|(1<<j) for i,j in itertools.combinations(range(12),2)))
            s=badsubset(pts)
            if s:
                killed[s.bit_count()]+=1
                if example is None:
                    example=(sorted(pts),s,sorted(Counter((s&p).bit_count() for p in pts if (s&p).bit_count()>=2).items()))
            else:
                local["survive_subset_Melchior"]+=1
                survivors.append([ri,bi,sorted(pts)])
    summary.update(local)
    records.append([ri,bi,dict(local)])
print("Counts:",dict(summary))
print("Rejected by smallest nonpencil subfamily size:",sorted(killed.items()))
print("Example (all projective vertex masks, violating subfamily mask, t-vector):",example)
print("Survivors by profile pair:",[(i,j,v["survive_subset_Melchior"]) for i,j,v in records if v.get("survive_subset_Melchior")])
with open(os.path.join(path,"combined.json"),"w") as f: json.dump([records,survivors,example],f)
```
