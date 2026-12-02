```python
from collections import Counter
from itertools import permutations
from time import monotonic
from pysat.solvers import Solver

def tri(a,b,c): return min((a,b,c),(b,c,a),(c,a,b))
def rot(F):
    S=[{} for _ in range(1+max(map(max,F)))]
    for a,b,c in F: S[a][b]=c; S[b][c]=a; S[c][a]=b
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
                if b not in I: I[b]=len(V); V.append(b); P.append(u)
                out.append(I[b])
        return bytes(out)
    d=min(len(R[w]) for w in R[v])
    return min(code(w,e) for w in R[v] if len(R[w])==d for e in (1,-1))
def expand(L):
    ans={}
    for F in L:
        R=rot(F); x=len(R)
        for v,r in enumerate(R):
            d=len(r)
            for t in range(1,(d-2)//2+1):
                for i in range(d if 2*t+2!=d else d//2):
                    q=[r[(i+j)%d] for j in range(t+2)]
                    H=(F-{tri(v,a,b) for a,b in zip(q,q[1:])})|{
                        tri(x,a,b) for a,b in zip(q,q[1:])}|{tri(v,q[0],x),tri(v,x,q[-1])}
                    T=rot(H); md=min(map(len,T))
                    candidates=[u for u in range(len(T)) if len(T[u])==md]
                    inv=[tuple(sorted(len(T[w]) for w in T[u])) for u in candidates]
                    small=min(inv)
                    ans.setdefault(min(root(T,u) for u,i0 in zip(candidates,inv) if i0==small),H)
    return list(ans.values())

# Two independent color bits; the third SAT bit is their XOR.
# A neighborhood has >=3 colors iff none of these three coordinates is constant.
def cnf(N):
    C=[]; z=3*len(N)+1
    for v,A in enumerate(N):
        a,b,c=3*v+1,3*v+2,3*v+3
        C.extend(((a,b,-c),(-a,-b,-c),(a,-b,c),(-a,b,c)))
        for j in (1,2,3):
            xs=[3*u+j for u in A]
            C.extend(([-(z+v)]+xs,[-(z+v)]+[-x for x in xs]))
    return C
spec={5:((0,1,2,0,1),(7,28)),6:((0,1,2,0,1,2),(7,56))}
def enc(s):
    n=0
    for c in s: n=4*n+c
    return n
words={k:{enc([s[c] for c in p]) for s in permutations(range(4))} for k,(p,_) in spec.items()}
layouts={}
def layout(n,h):
    if (n,h) in layouts: return layouts[n,h]
    out=[]
    for k,(pat,roles) in spec.items():
        if k>=h: continue
        for i in range(h):
            p=tuple((i+j)%h for j in range(k))
            fix=tuple((3*v+j if c>>(j-1)&1 else -(3*v+j)) for v,c in zip(p,pat) for j in (1,2))
            allow=tuple(sum(1<<v for j,v in enumerate(p) if not (role>>j&1)) for role in roles)
            ask=tuple(fix+tuple(3*n+1+v for v in range(n) if not a>>v&1) for a in allow)
            out.append((k,i,p,allow,ask))
    layouts[n,h]=out
    return out

start=monotonic(); L=[frozenset(f for i in range(4) for f in (tri(4,i,(i+1)%4),tri(5,(i+1)%4,i)))]
hist=Counter(); calls=Counter(); badex={}; diskcount=0
for n,expect in enumerate((1,1,2,4,10,25,87,313,1357,6244,30926),6):
    if n>6: L=expand(L)
    assert len(L)==expect
    for F in L:
        R=rot(F); classes={}
        for v,r in enumerate(R):
            if len(r)>min(spec):
                classes.setdefault((len(r),tuple(sorted(len(R[w]) for w in r))),[]).append(v)
        reps=[]
        for vs in classes.values():
            if len(vs)==1: reps+=vs; continue
            seen=set()
            for v in vs:
                key=root(R,v)
                if key not in seen: seen.add(key); reps.append(v)
        for v in reps:
            diskcount+=1; r=R[v]; h=len(r)
            order=r+[a for a in range(n) if a!=v and a not in r]
            inv={u:j for j,u in enumerate(order)}
            N=[tuple(inv[b] for b in R[a] if b!=v) for a in order]
            assert min(map(len,N))>=3 and all(set(N[j])&set(range(h))=={(j+1)%h,(j-1)%h} for j in range(h))
            ports=layout(n-1,h); hits=[0]*len(ports)
            with Solver(name='g3',bootstrap_with=cnf(N)) as s:
                for j,(k,i,p,allow,ask) in enumerate(ports):
                    for role in (0,1):
                        if hits[j]>>role&1: continue
                        sat=s.solve(assumptions=ask[role]); calls[k,sat]+=1
                        if not sat: continue
                        m=s.get_model()
                        col=[int(m[3*u]>0)+2*int(m[3*u+1]>0) for u in range(n-1)]
                        assert tuple(col[u] for u in p)==spec[k][0]
                        bad=sum(1<<u for u,A in enumerate(N) if len({col[b] for b in A})<3)
                        assert not (bad&~allow[role])
                        # Reuse this checked witness at all remaining ports whose
                        # word is a permutation of the target word.
                        doubled=col[:h]*2
                        for kk in spec:
                            if kk>=h: continue
                            word=enc(doubled[:kk]); mod=4**(kk-1)
                            offset=0 if kk==5 else h
                            for ii in range(h):
                                t=offset+ii
                                if t>=j and hits[t]!=3 and word in words[kk]:
                                    a,b=ports[t][3]
                                    hits[t]|=int(not (bad&~a))+2*int(not (bad&~b))
                                word=(word%mod)*4+doubled[ii+kk]
                        assert hits[j]>>role&1
                    hist[k,hits[j]]+=1
                    if hits[j]!=3 and (k,hits[j]) not in badex:
                        faces=tuple(sorted(tuple(sorted(inv[u] for u in f)) for f in F if v not in f))
                        badex[k,hits[j]]=(faces,p)
    print("order",n,"eligible disks",diskcount,"port role masks",dict(sorted(hist.items())),
          "elapsed",round(monotonic()-start,1),flush=True)
print("SAT calls",dict(calls),"first failures of sufficient templates",badex,flush=True)
for k in spec:
    t=sum(hist[k,b] for b in range(4))
    print("path vertices",k,"ports",t,"both-role ports",hist[k,3],"orientation-counted pairings certified at least",
          hist[k,3]*(hist[k,3]+1),"of",t*(t+1))
```
