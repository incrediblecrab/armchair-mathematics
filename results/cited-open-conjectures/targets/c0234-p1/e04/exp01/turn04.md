```python
from itertools import product, combinations
from collections import defaultdict
import sympy as sp

# Seek one explicit b(t)-orbit valid over every proper extension of F_p,
# for p=2,3, the characteristics missed by all three rational certificates.
# An invertible F_p-Mobius function at t outside F_p avoids 0,-1,infinity.
class FF:
    def __init__(self, p, d):
        self.p, self.q = p, q = p**d
        h = p**(d//2)
        def add0(x,y):
            v, s = 0, 1
            while x or y:
                v += ((x+y)%p)*s
                s *= p
                x //= p
                y //= p
            return v
        tab = [[add0(i,j) for j in range(q//h)] for i in range(q//h)]
        self.A = (lambda x,y:x^y) if p==2 else (
            lambda x,y:tab[x%h][y%h]+h*tab[x//h][y//h])
        self.N = [sum((-((i//p**j)%p)%p)*p**j for j in range(d)) for i in range(q)]
        for mod in range(1,q):
            if mod%p==0: continue
            red = [sum((-c*((mod//p**j)%p)%p)*p**j for j in range(d)) for c in range(p)]
            powers = []
            x = 1
            while True:
                powers.append(x)
                x = self.A((x*p)%q,red[x//(q//p)])
                if x==1: break
            if len(powers)==q-1: break
        assert len(powers)==q-1
        self.mod = mod
        log = [0]*q
        for i,x in enumerate(powers): log[x]=i
        self.M = lambda x,y: powers[(log[x]+log[y])%(q-1)] if x and y else 0
        self.I = [None]+[powers[-log[x]%(q-1)] for x in range(1,q)]

def labels(p):
    ls = [(0,x,0,1) for x in range(1,p-1)]
    for v in product(range(p),repeat=4):
        a,b,c,d=v
        if (a*d-b*c)%p and next(x for x in v if x)==1:
            ls.append(v)
    return sorted(ls,key=lambda v:(sum(x!=0 for x in v),v))

def evaluate(F,v):
    a,b,c,d=v
    top=F.A[F.p][0] if False else F.A(F.M(a,F.p),b)
    return F.M(top,F.I[F.A(F.M(c,F.p),d)])

def sets(m):
    return [[u for u in combinations(range(m),j) if all((i+1)%m not in u for i in u)]
            for j in range(1,m//2+1)]

def search(p,m):
    F=FF(p,8)
    A,M,N=F.A,F.M,F.N
    ls=labels(p)
    val=[evaluate(F,v) for v in ls]
    edge=[[M(b,A(1,c)) for c in val] for b in val]
    start=ls.index((1,0,0,1))
    idx=range(len(ls))
    groups=sets(m)
    split=m//2
    hits=0
    def path(seq):
        v=0
        for i,j in zip(seq,seq[1:]): v=A(v,edge[i][j])
        return v
    for mid in idx:
        part=defaultdict(list)
        for word in product(idx,repeat=split-1):
            seq=(start,)+word+(mid,)
            part[path(seq)].append(seq)
        for word in product(idx,repeat=m-split-1):
            for left in part.get(N[path((mid,)+word+(start,))],()):
                seq=left+word
                z=[edge[seq[i]][seq[(i+1)%m]] for i in range(m)]
                hits+=1
                valid=True
                for group in groups[1:]:
                    v=0
                    for u in group:
                        term=1
                        for i in u: term=M(term,z[i])
                        v=A(v,term)
                    if v:
                        valid=False
                        break
                if valid: return [ls[i] for i in seq],hits
    return None,hits

def symbolic_certificate(p,bs):
    t=sp.Symbol("t")
    P=lambda v:sp.Poly(v,t,modulus=p)
    u=[P(a*t+b) for a,b,c,d in bs]
    v=[P(c*t+d) for a,b,c,d in bs]
    m=len(bs)
    nums=[]
    for group in sets(m):
        total=P(0)
        for tup in group:
            term=P(1)
            for i in range(m):
                if i in tup: term *= -u[i]
                elif (i-1)%m in tup: term *= u[i]+v[i]
                else: term *= v[i]
            total+=term
        nums.append(total.as_expr())
    assert not any(nums)
    return [str(sp.cancel(x.as_expr()/y.as_expr())) for x,y in zip(u,v)],nums

def replay(F,forms):
    A,M,N,I=F.A,F.M,F.N,F.I
    bs=[evaluate(F,v) for v in forms]
    z=[x for b in bs for x in (N[A(1,b)],b,1)]
    n=len(z)
    w=[1]
    for x in z[:-1]: w.append(I[M(x,w[-1])])
    h=M(w[-1],z[-1])
    if n%2: tail=[M(x,h if j%2 else I[h]) for j,x in enumerate(w)]
    else:
        assert h==N[1]
        tail=[N[x] for x in w]
    stats=[]
    for k in (2*n-5,2*n-4):
        L,R=[0]*(k+1),[0]*(k+1)
        vs=[]
        for j,x in enumerate(w+tail):
            assert x
            side=j%2
            v,other=(R,L) if side else (L,R)
            vs.append((side,tuple(v)))
            v[0]=A(v[0],x)
            for i in range(2,k+1):
                rhs=M(R[0],L[i-2]) if i%4>=2 else M(L[0],R[i-2])
                v[i]=A(rhs,N[other[i]])
                if i==2 and not side: L[1]=L[2]
        for j,(side,v) in enumerate(vs):
            u=vs[(j+1)%len(vs)][1]
            l,r=(u,v) if side else (v,u)
            assert all(A(l[i],r[i])==(M(r[0],l[i-2]) if i%4>=2 else M(l[0],r[i-2]))
                       for i in range(2,k+1))
        assert not any(L+R) and len(set(vs))==2*n
        stats.append((k,len(set(vs))))
    return (F.q,bs,stats)

for p in (2,3):
    for m in (4,5,7):
        bs,hits=search(p,m)
        print("p,m",p,m,"M1-zero candidates visited",hits,flush=True)
        if bs is not None:
            print("  b(t), cleared matching numerators:",symbolic_certificate(p,bs),
                  "equation (1) checks:",[replay(FF(p,d),bs) for d in (2,3)],flush=True)
        else:
            print("  No orbit in this degree-one alphabet (not a graph obstruction).",flush=True)
```
