```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from time import monotonic

def bits(z):
    while z:
        b=z&-z
        yield b.bit_length()-1
        z^=b

def adj(H):
    A=list(H)
    for j,m in enumerate(H):
        for i in bits(m): A[i]|=1<<j
    return A

def path6(A):
    def go(v,m,d):
        return d==6 or any(go(w,m|A[v]|(1<<w),d+1) for w in bits(A[v]&~m))
    return any(go(i,1<<i,1) for i in range(len(A)))

def roots():
    seen=set()
    for d in range(4):
        sq=(0,1,2+(d&1),5+(d&2))
        for n in (8,9):
            for e in range(4 if n==8 else 64):
                H=sq+((1,18,20+((e&1)<<5),56+((e&2)<<5)) if n==8 else
                      (1,18,20+((e&1)<<5),24+((e&6)<<4),40+((e&8)<<1)+((e&48)<<2)))
                A=adj(H); p=list(range(n))
                if n==8: p[1],p[3],p[5],p[7]=3,1,7,5
                else: p[7],p[8]=8,7
                alt=tuple(sum(1<<i for i in range(j) if A[p[j]]>>p[i]&1) for j in range(n))
                key=min(H,alt)
                if key in seen: continue
                seen.add(key)
                if not path6(A): yield H

def templates(k):
    F={}
    for p in permutations(range(6)):
        if p[0]>p[-1] or (k==4 and abs(p.index(4)-p.index(5))!=1): continue
        def edge(i,j): return abs(p.index(i)-p.index(j))==1
        g=sum(1<<b for b,(i,j) in enumerate(combinations(range(k),2)) if edge(i,j))
        t=tuple(sum(1<<i for i in range(k) if edge(i,j)) for j in range(k,6))
        F.setdefault(g,set()).add(t)
    return F
F5,F4=templates(5),templates(4)

def signature(A,I):
    return sum(1<<b for b,(i,j) in enumerate(combinations(I,2)) if A[i]>>j&1)

def groups(cols,U,I):
    q=[U]
    for i in I: q=[z&~cols[i] for z in q]+[z&cols[i] for z in q]
    return q

class Arena:
    def __init__(self,H):
        n=self.n=len(H); a=adj(H)
        raw=(1<<(1<<n))-1
        col=[raw//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
        legal=col[0]|col[1]|col[2]|col[3]
        for I in combinations(range(n),5):
            f=F5.get(signature(a,I))
            if f:
                q=groups(col,legal,I)
                for x, in f: legal&=~q[x]
        T=self.T=list(bits(legal)); self.it={m:n+j for j,m in enumerate(T)}
        E=(1<<len(T))-1
        col=[sum(1<<j for j,s in enumerate(T) if s>>i&1) for i in range(n)]
        forb={}
        for I in combinations(range(n),4):
            f=F4.get(signature(a,I))
            if f:
                q=groups(col,E,I)
                for x,y in f:
                    u,v=q[x],q[y]
                    if u and v: forb[u]=forb.get(u,0)|v
        bad=[0]*len(T)
        for u,v in forb.items():
            for j in bits(u): bad[j]|=v
        assert all(not (z>>j&1) for j,z in enumerate(bad))
        h=[v|(1<<i) for i,v in enumerate(a)]
        self.N=[v|(z<<n) for v,z in zip(h,col)]+[v|((E^z)<<n) for v,z in zip(T,bad)]
        self.full=(1<<len(self.N))-1
        C=self.C=list(combinations_with_replacement(range(n),3))
        ix=self.ix={c:j for j,c in enumerate(C)}
        step=[list(bits(z)) for z in h]
        self.M=[sorted({ix[tuple(sorted(d))] for d in product(step[i],step[j],step[k])})
                for i,j,k in C]
        self.safe=[self.full&~(self.N[i]|self.N[j]|self.N[k]) for i,j,k in C]

    def solve(self,W,req):
        while True:
            if any(not (W[c]>>r&1) for c,r in req): return None
            unions={0:0}
            for z in set(W):
                if z:
                    u=0
                    for r in bits(z):
                        u|=self.N[r]
                        if u==self.full: break
                    unions[z]=u
            D=[unions[z] for z in W]; new=[]
            for z,M in zip(W,self.M):
                for d in M:
                    z &= D[d]
                    if not z: break
                new.append(z)
            if new==W: return W
            W=new

def constraints(B,n):
    return [(B.ix[tuple(j for j in range(4) if j!=min(i,3))],4+i) for i in range(n-4)]

def experiment(H,end):
    n=len(H); low=(1<<n)-1
    B=Arena(H); req=constraints(B,n)
    W=B.solve(B.safe,req)
    if W is None: return "base",0,0,0
    children={}
    banned=0; calls=0
    def child(t):
        A=Arena(H+(t,))
        origin=list(range(n))+[B.it[t]]+[B.it[s&low] for s in A.T]
        pre=[0]*len(B.N)
        for v,u in enumerate(origin): pre[u]|=1<<v
        return A,[A.ix[c] for c in B.C],pre,constraints(A,n)
    # A vertex of type t, once observed, can be marked. A real evasion
    # state with robber on that vertex must still evade in its marked arena.
    # States at the original seed vertices retain their required statuses.
    for sweep in range(1,21):
        new=W.copy(); before=banned
        # First visit the types providing the fewest options to the
        # tightest known robber obligations.
        pressure=Counter()
        for c,r in req:
            for d in B.M[c]:
                z=W[d]&B.N[r]
                if not z&low:
                    for j in bits(z>>n): pressure[B.T[j]]+=1000//z.bit_count()
        order=sorted(B.T,key=lambda t:(-pressure[t],t))
        for t in order:
            if monotonic()>end: return "partial",sweep,calls,banned.bit_count()
            u=B.it[t]
            if banned>>u&1: continue
            if t not in children: children[t]=child(t)
            A,base,pre,req2=children[t]
            def lift(z):
                g=0
                for j in bits(z): g|=pre[j]
                return g
            unavailable=lift(banned)
            V=[z&~unavailable for z in A.safe]
            cache={z:lift(z) for z in set(W)}
            for d,z in zip(base,W): V[d]&=cache[z]
            V=A.solve(V,req2); calls+=1
            if V is None:
                banned|=1<<u
                for c in range(len(new)): new[c]&=~(1<<u)
            else:
                for c,d in enumerate(base):
                    if not V[d]>>n&1: new[c]&=~(1<<u)
            if pressure[t] and new!=W:
                probe=B.solve(new,req)
                if probe is None: return "promotion",sweep,calls,banned.bit_count()
                new=probe
        W1=B.solve(new,req)
        if W1 is None: return "promotion",sweep,calls,banned.bit_count()
        if W1==W and banned==before: return "stable",sweep,calls,banned.bit_count()
        W=W1
    return "sweep-cap",20,calls,banned.bit_count()

L=sorted(roots(),key=lambda H:(len(H),H[4:],(H[2]&1)+(H[3]&2)))
assert len(L)==154
# Finish eight-vertex roots first; the larger roots are interleaved by diagonal pattern.
end=monotonic()+245
counts=Counter(); work=Counter(); first={}; done=0
for H in L:
    if monotonic()>end: break
    s,i,j,b=experiment(H,min(end,monotonic()+9))
    d=(H[2]&1)+(H[3]&2)
    counts[d,len(H),s]+=1; work[s]+=j; first.setdefault(s,(H,i,j,b)); done+=1
    if done==12:
        print("all order-eight results",sorted(counts.items()),flush=True)
print("counts (diagonals, order, status)",sorted(counts.items()))
print("not tested",len(L)-done,"marked-child solves",dict(work))
print("first per status (rows, sweep, child solves, globally forbidden types)",first)
```
