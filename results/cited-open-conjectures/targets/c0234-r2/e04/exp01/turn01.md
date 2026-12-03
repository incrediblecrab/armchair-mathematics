```python
from itertools import product
from random import Random

def field(q):
    def mul4(a,b):
        t = ((a << 1) ^ (7 if a & 2 else 0))
        return (a if b & 1 else 0) ^ (t if b & 2 else 0)
    A = [[a^b if q==4 else (a+b)%5 for b in range(q)] for a in range(q)]
    M = [[mul4(a,b) if q==4 else a*b%5 for b in range(q)] for a in range(q)]
    N = [next(b for b in range(q) if A[a][b]==0) for a in range(q)]
    I = [0]+[next(b for b in range(1,q) if M[a][b]==1) for a in range(1,q)]
    return A,M,N,I

def experiment(q):
    A,M,N,I = field(q)
    S = range(1,q)
    def step(L,R,left,d):
        k=len(L)-1
        L,R=list(L),list(R)
        if left: L[0]=A[L[0]][d]
        else: R[0]=A[R[0]][d]
        for i in range(2,k+1):
            t=M[R[0]][L[i-2]] if i%4 in (2,3) else M[L[0]][R[i-2]]
            if left:
                L[i]=A[t][N[R[i]]]
                if i==2: L[1]=L[2]
            else: R[i]=A[t][N[L[i]]]
        return tuple(L),tuple(R)
    def adjacent(L,R):
        return L[1]==L[2] and R[1]==0 and all(
            A[L[i]][R[i]]==(M[R[0]][L[i-2]] if i%4 in (2,3) else M[L[0]][R[i-2]])
            for i in range(2,len(L)))
    def encode(L,R,n):
        return [(1,1),(L[0],R[0])]+[
            (L[2*d-2],R[2*d-3]) if d%2 else (R[2*d-2],L[2*d-3])
            for d in range(2,n)]
    def shear(E,left,d):
        V=E[:]
        for j in range(1,len(E)):
            a,b=E[j]
            if j%2==int(left): a=A[a][M[d][E[j-1][0]]]
            else: b=A[b][M[d][E[j-1][1]]]
            V[j]=(a,b)
        return V
    def path(edges):
        older=old=[1]
        for e in edges:
            t=old+[0]*max(0,len(older)+1-len(old))
            for j,b in enumerate(older,1): t[j]=A[t[j]][M[e][b]]
            older,old=old,t
        return old
    def Q(c):
        t=path(c[:-1])
        for j,b in enumerate(path(c[1:-2]),1): t[j]=A[t[j]][M[c[-1]][b]]
        return t
    def weights(w):
        return tuple(I[M[a][b]] for a,b in zip(w,w[1:]))+(N[I[M[w[-1]][w[0]]]],)
    def circuit(c):
        n=len(c); k=2*n-4; z=(0,)*(k+1)
        w=[1]
        for e in c[:-1]: w.append(I[M[e][w[-1]]])
        assert weights(w)==tuple(c)
        L=R=z; E=encode(L,R,n); seen=[set(),set()]
        for j,d in enumerate(w+[N[a] for a in w]):
            left=j%2==0
            seen[j%2].add(L if left else R)
            L,R=step(L,R,left,d)
            E=shear(E,left,d)
            assert adjacent(L,R) and E==encode(L,R,n)
        assert L==R==z and list(map(len,seen))==[n,n]
        return ''.join(map(str,w))

    rng=Random(20261203)
    checks=0
    for n in (4,6,8,10,14,20,38):
        k=2*n-4
        for trial in range(10):
            L=[rng.randrange(q) for _ in range(k+1)]; L[1]=L[2]
            L,R=step(L,(0,)*(k+1),False,rng.randrange(q))
            assert adjacent(L,R)
            E=encode(L,R,n)
            for j in range(2*n):
                d=rng.choice(S); left=j%2==0
                L,R=step(L,R,left,d); E=shear(E,left,d)
                assert E==encode(L,R,n) and adjacent(L,R)
                checks+=1
    print("q, arbitrary-edge shear checks:",q,checks)
    for n in (4,6):
        z=(0,)*(2*n-3); backwards={}
        for w in product(S,repeat=n):
            L=R=z
            for j,d in enumerate(w): L,R=step(L,R,j%2==1,d)
            backwards[L,R]=1+backwards.get((L,R),0)
        join=first=0
        for w in product(S,repeat=n):
            L=R=z
            for j,d in enumerate(w): L,R=step(L,R,j%2==0,d)
            b=backwards.get((L,R),0)
            assert bool(b)==(not any(Q(weights(w))[1:]))
            join+=b; first+=bool(b)
        print("q,n,halfwords,closable,ordered joins:",q,n,(q-1)**n,first,join)

    for n in (4,6,8,10,12):
        survivors=hits=dep=dep_hits=0; witness=None
        for p in product(S,repeat=n-3):
            o=e=1; h=1
            for j,a in enumerate(p):
                h=A[h][a]
                if j%2: e=M[e][a]
                else: o=M[o][a]
            ratio=N[M[e][I[o]]]; den=A[1][ratio]
            if den: xs=(M[N[h]][I[den]],) if h else ()
            else: xs=S if not h else ()
            if not den and not h: dep+=1
            for x in xs:
                c=p+(x,M[ratio][x],1); survivors+=1
                coeff=Q(c)
                assert coeff[0]==1 and coeff[1]==coeff[-1]==0
                if any(coeff[1:]): continue
                hits+=1; dep_hits+=not den
                if witness is None or n<=8:
                    w=circuit(c)
                    if witness is None: witness=(''.join(map(str,c)),w)
        print("q n prefixes dependent-prefixes survivors normalized-hits dependent-hits first(c,w):",
              q,n,(q-1)**(n-3),dep,survivors,hits,dep_hits,witness,flush=True)
for q in (4,5): experiment(q)
```
