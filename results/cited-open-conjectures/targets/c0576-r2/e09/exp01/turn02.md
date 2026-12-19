```python
from pathlib import Path
src = r'''
from kv_8_fano_curve_v1 import *
from itertools import combinations_with_replacement
from math import prod
from collections import deque
from functools import reduce

# Store rows as sum(c_i z_i) >= rhs; point and empty heights vanish.
def row(terms,rhs=0):
    c=Counter()
    for f,m in terms:
        if rk[f]>=2: c[f]+=m
    return tuple(sorted((f,m) for f,m in c.items() if m)),rhs

def packrows():
    rows=set()
    for p,b in intervals:
        rows.add(row([(b,1),(p,-1)]))
        mid=[f for f in between(p,b) if rk[f]>=2]
        def extend(i,used,sel):
            for j in range(i,len(mid)):
                f=mid[j]
                if (f&~p)&used: continue
                new=sel+(f,)
                if len(new)>=2:
                    # Smallest possible upper endpoint gives the strongest row.
                    if cl[reduce(int.__or__,new)]==b:
                        rows.add(row([(b,1),(p,len(new)-1)]+[(s,-1) for s in new]))
                extend(j+1,used|(f&~p),new)
        extend(0,0,())
    return sorted(rows)

# For any triple of rank-2 pencils U_L (heights 1[L<=F]), U_L^2=0.
# Hence a nonzero product of three distinct pencils comes from the
# zero-volume nef sum Z of the three, with Z^3=6 prod U_L.
def pencilrows():
    # Orbit reduction is only to accelerate Chow multiplication.
    res=set(); seen=set(); nz=0
    for ls in combinations(lev[2],3):
        if ls in seen: continue
        orb={tuple(sorted(g[l] for l in ls)) for g in aut}
        seen.update(orb)
        ds=[heights(lambda f: int(sub(l,f))) for l in ls]
        c=curve(ds)
        if not c: continue
        assert dot(c,amp)>0
        nz+=len(orb)
        c=primitive(c)
        for g in aut: res.add(row([(g[f],v) for f,v in c.items()],1))
    return sorted(res),nz

def basecases():
    for rs in triples():
        stab=[g for g in aut if set(g[r] for r in rs)==set(rs)]
        for hs in [(3,3,3)]+list(set(permutations((3,3,4)))):
            if hs!=min(tuple(hs[rs.index(g[r])] for r in rs) for g in stab): continue
            stab2=[g for g in stab if all(hs[i]==hs[rs.index(g[r])] for i,r in enumerate(rs))]
            for t in lev[4]:
                if t==min(g[t] for g in stab2):
                    yield rs,hs,t

def bounds(case):
    rs,hs,t=case
    lo=[0]*256; hi=[0]*256
    for f in var: hi[f]=6
    lo[E]=hi[E]=8; lo[t]=6
    for r,h in zip(rs,hs): lo[r]=hi[r]=h
    for _,xs,_ in anchors(rs):
        for x in xs: lo[x]=max(lo[x],sum(hs)-8)
    return lo,hi

class Prop:
    def __init__(self,rows):
        self.rows=rows
        self.touch=defaultdict(list)
        for i,(cs,_) in enumerate(rows):
            for f,m in cs: self.touch[f].append(i)
    def run(self,lo,hi,init=None):
        q=deque(range(len(self.rows)) if init is None else init)
        queued=set(q)
        while q:
            i=q.popleft(); queued.discard(i)
            cs,rhs=self.rows[i]
            slack=sum(m*(hi[f] if m>0 else lo[f]) for f,m in cs)-rhs
            if slack<0:return False
            for f,m in cs:
                if m>0:
                    v=hi[f]-slack//m
                    if v<=lo[f]: continue
                    lo[f]=v
                else:
                    v=lo[f]+slack//(-m)
                    if v>=hi[f]: continue
                    hi[f]=v
                for j in self.touch[f]:
                    if j not in queued: q.append(j); queued.add(j)
        return True
if __name__=='__main__':
    import pickle,time
    begin=time.monotonic()
    packs=packrows()
    curves,nz=pencilrows()
    print('pack rows',len(packs),'nonzero pencil triples',nz,'distinct cuts',len(curves))
    print('cut signatures',Counter(tuple(sorted(v for f,v in c)) for c,_ in curves))
    prop=Prop(packs+curves)
    cases=list(basecases())
    alive=[]
    for case in cases:
        lo,hi=bounds(case)
        if prop.run(lo,hi): alive.append((case,lo,hi))
    print('cases before',Counter(tuple(sorted(h)) for r,h,t in cases),'after',Counter(tuple(sorted(c[1])) for c,l,u in alive))
    for typ in [(3,3,3),(3,3,4)]:
        from math import log2
        sizes=sorted((sum(log2(u[f]-l[f]+1) for f in var),j) for j,(c,l,u) in enumerate(alive) if tuple(sorted(c[1]))==typ)
        if sizes: print(typ,'domain bits and sample indices',sizes[0],sizes[len(sizes)//2],sizes[-1])
    print('seconds',round(time.monotonic()-begin,2))
    with open('kv_fano_search_v2.pkl','wb') as out:pickle.dump((packs,curves,alive),out)
'''
path=Path('kv_fano_search_v2.py')
if path.exists(): assert path.read_text()==src
else: path.write_text(src)
exec(compile(src,str(path),'exec'))
```
