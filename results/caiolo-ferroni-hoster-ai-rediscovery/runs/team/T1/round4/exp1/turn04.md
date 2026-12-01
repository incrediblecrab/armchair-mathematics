```python
from math import comb
from itertools import product
from functools import cache

# In the least-element flat labeling, order the tip first, then the legs.
# Delete the tip label from a saturated chain of the unrelaxed spike.
# The resulting leg sequence is pi[:-1], where pi is a permutation of
# [r] with pi[-2]<pi[-1]: the final leg label is the smaller of a pair.
# If the tip occupies position k+1, the multiplicity is p^k, also for
# k=r-1 (there are p^(r-1) balanced hyperplanes). Standardizing pi[:-1]
# to sigma gives exactly r-sigma[-1] choices for the omitted letter.

def add(a,b):
    return [v+w for v,w in zip(a,b)]

def sub(a,b):
    return [v-w for v,w in zip(a,b)]

def pad(a,n):
    assert len(a)<=n or not any(a[n:])
    return (a+[0]*n)[:n]

def mul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j]+=x*y
    return v

R=100
L=[[1]]             # stable ascents, no boundary restriction
C=[None,[0]]        # first and last comparison descending, weight s+1-last
last_weight=[None]  # stable ascents, weight s+1-last
for first_descent in (False,True):
    down,up=[[1]],[[0]]
    if not first_descent:
        L.append([1])
        last_weight.append([1])
    for s in range(2,R+1):
        m=s//2+1
        both=[pad(add(a,b),m) for a,b in zip(down,up)]
        tot=[sum(col) for col in zip(*both)]
        left=[0]*m
        right=tot[:]
        nd,nu=[],[]
        for j in range(1,s+1):
            nd.append(right[:])
            nu.append([0]*m if first_descent and s==2 else [0]+left[:-1])
            if j<s:
                left=add(left,pad(down[j-1],m))
                right=sub(right,both[j-1])
        down,up=nd,nu
        if first_descent:
            C.append([sum((s+1-j)*v for j,v in enumerate(col,1))
                      for col in zip(*down)])
        else:
            allstates=[add(a,b) for a,b in zip(down,up)]
            L.append([sum(col) for col in zip(*allstates)])
            last_weight.append([sum((s+1-j)*v for j,v in enumerate(col,1))
                                for col in zip(*allstates)])

def permutation_columns(r):
    # Split the standardized word around the minimum. The prefix has
    # stable ascents; the suffix starts and ends with a descent. For s
    # suffix letters, the mean original rank of its jth order statistic
    # is jr/(s+1), giving the binomial factor below without fractions.
    m=(r-1)//2+1
    cols=[]
    for k in range(r-1):
        cols.append(pad([0]+[comb(r,k)*a for a in mul(L[k],C[r-1-k])],m))
    return cols+[pad(last_weight[r-1],m)]

def gamma(h):
    h=h[:]
    n=len(h)-1
    g=[]
    for k in range(n//2+1):
        a=h[k]
        g.append(a)
        for j in range(n-2*k+1):
            h[k+j]-=a*comb(n-2*k,j)
    assert not any(h)
    return g

# Independently extract the monomial columns by the flat formula.
A=[[1]]
B=[[1]]
M=[None]
for n in range(1,R+1):
    v=A[-1]
    a=[(k+1)*(v[k] if k<len(v) else 0)+(n-k)*(v[k-1] if k else 0)
       for k in range(n)]
    A.append(a)
    f=[1]+[0]*n
    der=[0]*(n+1)
    for j in range(n+1):
        c=comb(n,j)
        for i,b in enumerate(A[j]):
            der[i]+=(-1)**(n-j)*c*b
            if j:
                f[i+1]+=c*b
    B.append(gamma(f))
    M.append(gamma([a[i]-der[i]-der[i+1] for i in range(n)]))
for r in range(3,R+1):
    cols=permutation_columns(r)
    eg=gamma(A[r])
    for k,v in enumerate(cols):
        w=pad([comb(r,k)*a for a in mul(B[k],M[r-k])],len(eg))
        if k==r-1:
            w=sub(w,eg)
        assert v==w,(r,k,v,w)
print("All monomial gamma columns agree, ranks 3..100:",
      sum(range(3,R+1)),"polynomial identities",flush=True)

def matrix_flats(r,p):
    tip=(1,)*r
    points=[tip]+[tuple((int(i==j)+a)%p for j in range(r))
                  for i in range(r) for a in range(p)]
    top=(1<<len(points))-1
    hyper=set()
    for pivot in range(r):
        for tail in product(range(p),repeat=r-pivot-1):
            u=(0,)*pivot+(1,)+tail
            hyper.add(sum(1<<j for j,v in enumerate(points)
                          if sum(x*y for x,y in zip(u,v))%p==0))
    flats={top}
    for h in hyper:
        flats.update([f&h for f in flats])
    ch=[sum(1<<(1+i*p+a) for i,a in enumerate(aa))
        for aa in product(range(p),repeat=r) if (1+sum(aa))%p==0]
    assert len(ch)==p**(r-1) and set(ch)<=flats
    return top,flats,ch

def flag_gamma(top,flats,r):
    flags={0:{0:1}}
    ranks={0:0}
    for f in sorted(flats-{0},key=int.bit_count):
        lower=[t for t in flags if t&f==t]
        rk=max(ranks[t] for t in lower)+1
        assert rk<=r
        ranks[f]=rk
        bit=0 if f==top else 1<<(rk-1)
        vals={}
        for t in lower:
            for m,c in flags[t].items():
                vals[m|bit]=vals.get(m|bit,0)+c
        flags[f]=vals
    assert ranks[top]==r
    beta=[flags[top].get(i,0) for i in range(1<<(r-1))]
    for k in range(r-1):
        for m in range(len(beta)):
            if m>>k&1:
                beta[m]-=beta[m^(1<<k)]
    g=[0]*((r-1)//2+1)
    for s in range(1<<(r-2)):
        if not s&(s<<1):
            g[s.bit_count()]+=beta[(len(beta)-1)^s]
    return g

for r,p in ((4,2),(4,3),(5,2),(5,3),(7,2)):
    top,flats,ch=matrix_flats(r,p)
    N=len(ch)
    cols=permutation_columns(r)
    base=[sum(p**k*a for k,a in enumerate(col)) for col in zip(*cols)]
    eg=gamma(A[r])
    cases=range(N+1) if r<=4 else (0,1,N//2,N-1,N)
    done=0
    for b in cases:
        for h in ch[done:b]:
            flats.remove(h)
            for i in range(top.bit_length()):
                if h>>i&1:
                    facet=h^(1<<i)
                    assert facet not in flats
                    flats.add(facet)
        done=b
        assert flag_gamma(top,flats,r)==[u+b*v for u,v in zip(base,eg)]
    print("Explicit matrix and flag inversion:",(r,p),"b =",list(cases),flush=True)
```
