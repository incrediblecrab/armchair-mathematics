```python
from collections import defaultdict, Counter
from functools import lru_cache
from math import comb, prod

# At the crossover i=m subtract n*exp(X) from the load. Then, with
# a=(1+u)s/v and b=(1+e)s/t, D/X=a+b+ab and all five extraction
# kernels are independent of BOTH m and n. At fixed s-load g only
# r<=g contributes, so the normalized determinant is a polynomial.
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def neg(x): return tuple(-a for a in x)
O=(0,0,0,0,0)
u,v,s,t,e=tuple(tuple(int(i==j) for i in range(5)) for j in range(5))
def poly(*xs): return dict(Counter(xs))
def mul(P,Q,cap):
    out=defaultdict(int)
    for x,h in P.items():
        for y,k in Q.items():
            if x[2]+y[2]<=cap: out[add(x,y)]+=h*k
    return dict(out)
def plus(*Ps):
    out=Counter()
    for P in Ps: out.update(P)
    return dict(out)
def shift(P,x): return {add(y,x):z for y,z in P.items()}
one=poly(O)
J=poly(s,add(e,s),t)
Z=plus(poly(v,add(e,v)),J,shift(J,u))
factors=(poly(O,u,v),plus(poly(O,e,v,add(e,v)),shift(J,u)),Z,poly(O,v,add(u,s),add(u,t)))
a=shift(poly(O,u),add(s,neg(v)))
b=shift(poly(O,e),add(s,neg(t)))
DoverX=plus(a,b,mul(a,b,100))
ev=add(e,v)
x=add(ev,t)
def fall(N,k): return prod(range(N-k+1,N+1))
def C(N,k): return comb(N,k) if 0<=k<=N else 0

def newton(grid):
    # Coefficients in C(m-m0,i) C(n-n0,j), i major.
    def diffs(col):
        out=[]
        while col:
            out.append(col[0])
            col=[b-a for a,b in zip(col,col[1:])]
        return out
    cols=list(zip(*map(diffs,grid)))
    return list(sum((tuple(x) for x in zip(*(diffs(list(col)) for col in cols))),()))

@lru_cache(None)
def kernels(g,m0,n0,mass):
    N=2*g+2                       # bidegree <= 2g+1
    grids={}
    for i in range(N):
        m=m0+i
        for j in range(N):
            n=n0+j
            # T_r = K_r (m+n)_g / C(m+n,m), K_r=C(m,r)C(m+n-r,m).
            T=[C(m,r)*fall(n,r)*fall(m+n-r,g-r) for r in range(g+1)]
            for r,tr in enumerate(T):
                for z,tz in enumerate(T):
                    for ch,wt in enumerate(((m+1)*(n+1),(m-r)*(n-z))):
                        key=ch,r,z
                        if key not in grids: grids[key]=[[0]*N for _ in range(N)]
                        grids[key][i][j]=tr*tz*wt
    basis={key:newton(grid) for key,grid in grids.items()}
    for key,co in basis.items():
        assert sum(C(N-1,i)*C(N-1,j)*co[i*N+j] for i in range(N) for j in range(N))==grids[key][-1][-1]
    mx=max(abs(x) for co in basis.values() for x in co)
    # Pack signed Newton coefficients in separate fixed-width digits.
    # This bound holds also after summing ALL tagged diagonals.
    bits=(20*(g+1)**2*(mass*8**g)**2*mx+1).bit_length()+2
    mask=sum(1<<(bits*i+bits-1) for i in range(N*N))
    K={key:sum(val<<(bits*i) for i,val in enumerate(co)) for key,co in basis.items()}
    return K,mask,bits,N

def run(pows,gs,m0=1,n0=1):
    cap=max(gs)
    H=one
    for p,F in zip(pows,factors):
        for _ in range(p): H=mul(H,F,cap)
    mass=prod(sum(F.values())**p for F,p in zip(factors,pows))
    layers=[]
    Q=H
    for r in range(cap+1):
        # center, left ev, left ev*a, right 1/ev, right b/ev.
        layers.append((Q,shift(Q,ev),shift(mul(Q,a,cap),ev),
                       shift(Q,neg(ev)),shift(mul(Q,b,cap),neg(ev))))
        Q=mul(Q,DoverX,cap)
    for g in gs:
        K,mask,bits,N=kernels(g,m0,n0,mass)
        left={key for layer in layers[:g+1] for dd in layer[1:3] for key in dd if key[2]==g}
        right={key for layer in layers[:g+1] for dd in layer[3:5] for key in dd if key[2]==g}
        loads=left & right
        def ok(P): return (mask+P)&mask==mask
        def badcoord(P):
            Q=P+mask
            for j in range(N*N):
                val=((Q>>(bits*j))% (1<<bits))-(1<<(bits-1))
                if val<0: return (*divmod(j,N),val)
        counts=Counter()
        first={}
        for load in sorted(loads):
            rows=[tuple(dd.get(load,0) for dd in layer) for layer in layers[:g+1]]
            di=[0]*(2*g+2)
            for r,(M,L0,L1,_,__) in enumerate(rows):
                if not(M or L0 or L1): continue
                for z,(M2,_,__,R0,R1) in enumerate(rows):
                    if M*M2: di[r+z]+=K[0,r,z]*(M*M2)
                    if L0*R0: di[r+z]-=K[1,r,z]*(L0*R0)
                    rest=L1*(R0+R1)+L0*R1
                    if rest: di[r+z+1]-=K[1,r,z]*rest
            full=sum(di)
            if not ok(full):
                counts['uncertified full']+=1
                first.setdefault('full',(load,badcoord(full)))
            elif full==0: counts['identically zero full']+=1
            for h,P in enumerate(di):
                if P:
                    counts['nonzero tagged polynomials']+=1
                    if not ok(P):
                        counts['uncertified tagged']+=1
                        first.setdefault('tag',(load,h,badcoord(P)))
            # The normalizing falling factorial vanishes when m+n<g.
            # Check this finite triangle without normalization, also test
            # a few unsimplified triples against the polynomial at origin.
            for m in range(m0,max(m0+1,g-n0)):
                for n in range(n0,max(n0+(m==m0),g-m)):
                    k=[C(m,r)*C(m+n-r,m) for r in range(g+1)]
                    M=sum(kr*h for kr,(h,*_) in zip(k,rows))
                    L=sum(kr*(m-r)*(l+ll) for r,(kr,(_,l,ll,__,___)) in enumerate(zip(k,rows)))//(n+1)
                    R=sum(kr*(n-r)*(v+vv) for r,(kr,(_,__,___,v,vv)) in enumerate(zip(k,rows)))//(m+1)
                    if m+n<g and L*R: counts['small positive-endpoint triples']+=1
                    if M*M<L*R:
                        print("FULL REVERSAL H powers",pows,"m,n",m,n,"relative load",load,"triple",(L,M,R),flush=True)
                        raise SystemExit
                    if (m,n)==(m0,n0):
                        constant=((full+mask)%(1<<bits))-(1<<(bits-1))
                        assert constant*C(m+n,m)**2==(m+1)*(n+1)*(M*M-L*R)*fall(m+n,g)**2
            if pows==(1,1,2,1) and g==2 and load==(0,3,2,-2,1):
                m,n=3,4
                k=[C(m,r)*C(m+n-r,m) for r in range(g+1)]
                M=sum(kr*row[0] for kr,row in zip(k,rows))
                L=sum(kr*(m-r)*sum(row[1:3]) for r,(kr,row) in enumerate(zip(k,rows)))//(n+1)
                R=sum(kr*(n-r)*sum(row[3:]) for r,(kr,row) in enumerate(zip(k,rows)))//(m+1)
                assert (L,M,R)==(6,450,1800)
                print("Ptolemy control",m,n,load,(L,M,R),flush=True)
        print("H exponents (13,17,37,18)",pows,"g",g,"m,n >=", (m0,n0),
              "possible positive-endpoint loads",len(loads),dict(counts),"first",first,flush=True)

run((1,1,2,1),[0,1,2,3,4,5,6,8])
run((3,2,1,2),[2,3,4,5])
run((5,3,3,2),[3,4])
```
