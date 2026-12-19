```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random
from pysat.solvers import Solver

def tri(a,b,c):
    return tuple(sorted((a,b,c)))

@lru_cache(None)
def polygons(i,j):
    if j-i<2:
        return ((),)
    return tuple(L+R+((i,k,j),) for k in range(i+1,j)
                 for L in polygons(i,k) for R in polygons(k,j))

@lru_cache(None)
def words(m,proper=True):
    ws=[(0,)]
    for i in range(1,m):
        ws=[w+(c,) for w in ws for c in range(min(3,max(w)+1)+1)
            if not proper or c!=w[-1]]
    return tuple(w for w in ws if not proper or w[-1]!=w[0])

@lru_cache(None)
def caps(m):
    ws=words(m)
    distinct={(i,j):sum(1<<l for l,w in enumerate(ws) if w[i]!=w[j])
              for i,j in combinations(range(m),2)}
    out=[]
    for F in polygons(0,m-1):
        B=(1<<len(ws))-1
        for f in F:
            for e in combinations(f,2):
                B &= distinct[e]
        out.append((B,F))
    return out

def pocket(r,m,h):
    # The U polygon is behind the interface path. Only its closing edge is
    # exposed to the outer face; the other h-1 edges border the W-U strip.
    U=tuple(range(m,m+h)); n=m+h
    F=set(tuple(U[k] for k in f) for f in r.choice(polygons(0,h-1)))
    i=j=0
    steps=[0]*(m-1)+[1]*(h-1); r.shuffle(steps)
    for step in steps:
        if step:
            F.add(tri(i,U[j],U[j+1])); j+=1
        else:
            F.add(tri(i,i+1,U[j])); i+=1
    O=tuple(range(m))+(U[-1],U[0])
    # Some, not necessarily all, exposed U-side edges receive an ear.
    for a,b in ((m-1,U[-1]),(U[-1],U[0]),(U[0],0)):
        if r.random()<0.45:
            F.add(tri(a,b,n))
            k=O.index(a)+1; O=O[:k]+(n,)+O[k:]; n+=1
    probs=[r.choice((0,.12,.4,.7)),r.choice((0,.15,.4,.8,1)),r.choice((0,.2,.6,1))]
    for f in sorted(F):
        if r.random()<probs[sum(v<m for v in f)]:
            F.remove(f)
            F.update(tri(a,b,n) for a,b in combinations(f,2)); n+=1
    # Retain exactly the same W path and no extra W-W chord.
    for _ in range(r.randrange(5)):
        D={}
        for f in sorted(F):
            for e in combinations(f,2):
                D.setdefault(e,[]).append(f)
        choices=[]
        for (a,b),fs in D.items():
            if len(fs)!=2: continue
            c,=set(fs[0])-{a,b}; d,=set(fs[1])-{a,b}
            if max(c,d)<m or tuple(sorted((c,d))) in D: continue
            choices.append((fs,tri(a,c,d),tri(b,c,d)))
        if not choices: break
        fs,x,y=r.choice(choices); F.difference_update(fs); F.update((x,y))
    F=tuple(sorted(F)); N=[set() for _ in range(n)]; incidence=Counter()
    for f in F:
        for a,b in combinations(f,2):
            N[a].add(b); N[b].add(a); incidence[a,b]+=1
    boundary={tuple(sorted((O[i-1],O[i]))) for i in range(len(O))}
    assert {e for e,x in incidence.items() if x==1}==boundary
    assert max(incidence.values())==2 and n-len(incidence)+len(F)==1
    assert all(any(v>=m for v in N[i]) for i in range(m))
    return F,O,N

def hall(m,N):
    U=set(range(m,len(N)))
    d={u:min(3,len(N[u]))-min(3,len(N[u]-U)) for u in U}
    owner={}
    def aug(u,seen):
        for v in N[u]&U:
            if v in seen: continue
            seen.add(v)
            if v not in owner or aug(owner[v],seen):
                owner[v]=u; return True
        return False
    return sum(d.values())-sum(aug(u,set()) for u in U for _ in range(d[u]))

def lit(v,c):
    return 4*v+c+1

def instance(N,m):
    C=[]
    for v in range(len(N)):
        z=[lit(v,c) for c in range(4)]
        C.append(z); C.extend([-x,-y] for x,y in combinations(z,2))
    switches={u:4*len(N)+u+1 for u in range(m,len(N))}
    for u,s in switches.items():
        for banned in combinations(range(4),min(3,len(N[u]))-1):
            C.append([-s]+[lit(v,c) for v in N[u] for c in range(4) if c not in banned])
    return C,switches

def bits(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x-=b

def wordstr(w):
    return ''.join(map(str,w))

def search():
    r=Random(830257)
    hist=Counter(); dist=Counter(); best=None; bestJ=None
    for idx in range(4800):
        m=r.choices((4,5,6,7),(1,3,4,3))[0]; h=r.randrange(3,9)
        F,O,N=pocket(r,m,h); n=len(N); deficit=hall(m,N)
        if not deficit: continue
        hist["Hall failures"]+=1
        C,S=instance(N,m)
        low=[S[u] for u in S if len(N[u])<=3]; high=[u for u in S if len(N[u])>=4]
        ws=words(m); A=J=0; conflicts={}
        with Solver(name='g4',bootstrap_with=C) as sol:
            for j,w in enumerate(ws):
                fix=[lit(i,c) for i,c in enumerate(w)]
                if sol.solve(assumptions=fix+list(S.values())):
                    A|=1<<j; continue
                f=fix+low
                if len(high)<2 or not sol.solve(assumptions=f): continue
                if not all(sol.solve(assumptions=f+[S[u]]) for u in high): continue
                Z=high[:]
                for u in high:
                    trial=[v for v in Z if u!=v]
                    if not sol.solve(assumptions=f+[S[v] for v in trial]): Z=trial
                assert len(Z)>=2
                J|=1<<j; conflicts[j]=tuple(Z)
            if J:
                hist["genuinely coupled patches"]+=1
                hist["genuinely coupled proper words"]+=J.bit_count()
            allcaps=caps(m)
            vals=[((A&B).bit_count(),-(J&B).bit_count(),i) for i,(B,G) in enumerate(allcaps)]
            hist["guarded polygon caps"]+=len(vals)
            hist["empty intersections"]+=sum(k==0 for k,z,i in vals)
            hist["singleton intersections"]+=sum(k==1 for k,z,i in vals)
            hist["caps exhibiting coupled rejection"]+=sum(z<0 for k,z,i in vals)
            k,z,i=min(vals); dist[m,k]+=1
            targets=[(False,k,z,i)]
            if any(z<0 for k,z,i in vals):
                targets.append((True,*min(t for t in vals if t[1]<0)))
            for joint,k,z,i in targets:
                key=(k,z,n,idx)
                old=bestJ if joint else best
                if old is not None and key>=old[0]: continue
                B,G=allcaps[i]
                allws=words(m,False)
                Awords=[wordstr(w) for w in allws if sol.solve(assumptions=[lit(v,c) for v,c in enumerate(w)]+list(S.values()))]
                info=dict(sample=idx,m=m,n=n,deficit=deficit,patch_outer=O,patch_faces=F,guarded_cap=G,
                          U_support=(len(Awords),len(allws)),U_proper_cycle=(A.bit_count(),len(ws)),W_support=B.bit_count(),
                          intersection=[wordstr(ws[j]) for j in bits(A&B)],
                          coupled_rejections=[(wordstr(ws[j]),conflicts[j]) for j in bits(J&B)])
                if joint: bestJ=key,info
                else: best=key,info
            if k==0 or any(t[0]==0 for t in vals):
                print("EMPTY: reconstruct via patch and guarded cap",best,flush=True)
                break
    print("counts",dict(hist))
    print("distribution (m,min cap intersection):",sorted(dist.items()))
    print("best overall",best)
    print("best with genuinely coupled conditional high-star conflict",bestJ)

search()
```
