```python
from collections import Counter
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

def tri(a,b,c):
    return min((a,b,c),(b,c,a),(c,a,b))

def rotations(F):
    S=[{} for _ in range(1+max(map(max,F)))]
    for a,b,c in F:
        S[a][b]=c; S[b][c]=a; S[c][a]=b
    R=[]
    for s in S:
        a=min(s); r=[a]
        while s[r[-1]]!=a: r.append(s[r[-1]])
        assert len(r)==len(s)
        R.append(r)
    return R

def root(R,v):
    def code(w,e):
        V=[v]; P=[w]; I={v:0}; out=bytearray()
        for i,u in enumerate(V):
            r=R[u]; j=r.index(P[i]); out.append(len(r))
            for l in range(len(r)):
                b=r[(j+e*l)%len(r)]
                if b not in I:
                    I[b]=len(V); V.append(b); P.append(u)
                out.append(I[b])
        return bytes(out)
    d=min(len(R[w]) for w in R[v])
    return min(code(w,e) for w in R[v] if len(R[w])==d for e in (1,-1))

def expand(L):
    ans={}
    for F in L:
        R=rotations(F); x=len(R)
        for v,r in enumerate(R):
            d=len(r)
            for t in range(1,(d-2)//2+1):
                for i in range(d if 2*t+2!=d else d//2):
                    q=[r[(i+j)%d] for j in range(t+2)]
                    H=(F-{tri(v,a,b) for a,b in zip(q,q[1:])})|{
                        tri(x,a,b) for a,b in zip(q,q[1:])}|{tri(v,q[0],x),tri(v,x,q[-1])}
                    T=rotations(H); md=min(map(len,T))
                    vs=[u for u in range(len(T)) if len(T[u])==md]
                    inv=[tuple(sorted(len(T[w]) for w in T[u])) for u in vs]; m=min(inv)
                    ans.setdefault(min(root(T,u) for u,i0 in zip(vs,inv) if i0==m),H)
    return list(ans.values())

def cnf(N):
    C=[]; z=3*len(N)+1
    for v,A in enumerate(N):
        a,b,c=3*v+1,3*v+2,3*v+3
        C.extend(((a,b,-c),(-a,-b,-c),(a,-b,c),(-a,b,c)))
        for j in (1,2,3):
            xs=[3*u+j for u in A]
            C.extend(([-(z+v)]+xs,[-(z+v)]+[-x for x in xs]))
    return C

@lru_cache(None)
def layout(n,h):
    ports=[]
    for k,roles in ((4,(5,10)),(3,(7,))):
        for i in range(h):
            p=tuple((i+j)%h for j in range(k))
            fix=tuple((3*v+j if c>>(j-1)&1 else -(3*v+j)) for c,v in enumerate(p) for j in (1,2))
            allow=tuple(sum(1<<v for j,v in enumerate(p) if not m>>j&1) for m in roles)
            ask=tuple(fix+tuple(3*n+1+v for v in range(n) if not a>>v&1) for a in allow)
            ports.append((k,p,fix,allow,ask))
    return ports

def checked(s,N):
    m=s.get_model()
    c=[int(m[3*u]>0)+2*int(m[3*u+1]>0) for u in range(len(N))]
    bad=sum(1<<v for v,A in enumerate(N) if len({c[u] for u in A})<min(3,len(A)))
    return c,bad

start=monotonic()
L=[frozenset(f for i in range(4) for f in (tri(4,i,(i+1)%4),tri(5,(i+1)%4,i)))]
hist=Counter(); extra=Counter(); witnesses={}; calls=Counter(); nd=0
for n,expect in enumerate((1,1,2,4,10,25,87,313,1357,6244,30926),6):
    if n>6: L=expand(L)
    assert len(L)==expect
    for F in L:
        R=rotations(F); groups={}
        for v,r in enumerate(R):
            if len(r)>=6:
                groups.setdefault((len(r),tuple(sorted(len(R[w]) for w in r))),[]).append(v)
        reps=[]
        for vs in groups.values():
            if len(vs)==1: reps+=vs; continue
            seen=set()
            for v in vs:
                key=root(R,v)
                if key not in seen: seen.add(key); reps.append(v)
        for v in reps:
            nd+=1; r=R[v]; h=len(r)
            order=r+[a for a in range(n) if a!=v and a not in r]
            inv={u:j for j,u in enumerate(order)}
            N=[tuple(inv[b] for b in R[a] if b!=v) for a in order]
            assert min(map(len,N))>=3 and all(set(N[j])&set(range(h))=={(j+1)%h,(j-1)%h} for j in range(h))
            ports=layout(n-1,h); hits=[0]*len(ports)
            with Solver(name='g3',bootstrap_with=cnf(N)) as s:
                for j,(k,p,fix,allow,ask) in enumerate(ports):
                    for role,a in enumerate(allow):
                        if hits[j]>>role&1: continue
                        sat=s.solve(assumptions=ask[role]); calls[k,sat]+=1
                        if not sat: continue
                        col,bad=checked(s,N)
                        assert tuple(col[u] for u in p)==tuple(range(k)) and not bad&~a
                        for t in range(j,len(ports)):
                            kk,pp,_,aa,_=ports[t]
                            if hits[t]==(1<<len(aa))-1 or len({col[u] for u in pp})!=kk: continue
                            for b,ab in enumerate(aa):
                                if not bad&~ab: hits[t]|=1<<b
                        assert hits[j]>>role&1
                    hist[k,hits[j]]+=1
                    if hits[j]!=(1<<len(allow))-1:
                        table=0
                        for m in range(1<<k):
                            ab=sum(1<<u for j0,u in enumerate(p) if not m>>j0&1)
                            if s.solve(assumptions=fix+tuple(3*(n-1)+1+u for u in range(n-1) if not ab>>u&1)):
                                col,bad=checked(s,N)
                                assert not bad&~ab and tuple(col[u] for u in p)==tuple(range(k))
                                table|=1<<m
                        extra[k,table]+=1
                        if (k,table) not in witnesses:
                            witnesses[k,table]=(tuple(sorted(tuple(sorted(inv[u] for u in f)) for f in F if v not in f)),p)
    print("order",n,"rim >=6 disks",nd,"role histogram",dict(sorted(hist.items())),
          "elapsed",round(monotonic()-start,1),flush=True)

assert nd==204657 and all(sum(v for (kk,b),v in hist.items() if kk==k)==1385424 for k in (3,4))
print("SAT calls",dict(calls),"exceptional profiles",dict(extra),"first examples",witnesses)
if not extra:
    q={3:874592+825635+hist[3,1],4:825635+hist[4,3],5:1385424,6:750258,7:344286}
    pairings={k:t*(t+1) for k,t in q.items()}
    print("Combined verified ports",q,"total",sum(q.values()),
          "verified orientation-counted pairings",pairings,"total",sum(pairings.values()))
```
