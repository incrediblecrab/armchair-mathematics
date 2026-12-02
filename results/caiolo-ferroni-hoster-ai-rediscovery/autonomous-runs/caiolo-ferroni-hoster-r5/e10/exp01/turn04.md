```python
from functools import cache
from fractions import Fraction as Q
from math import comb
from itertools import combinations

@cache
def ga(n,k,q):
    if k==0 or k==n:
        return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

@cache
def P(n,q):
    return 1 if not n else (q**n-1)*P(n-1,q)

def pg(k,T,q):
    v=1
    for a,b in zip((0,)+T,T+(k,)):
        v*=ga(k-a,b-a,q)*q**comb(b-a,2)
    return v

def ag(r,T,q):
    j=(T+(r,))[0]
    return (q**(r-j)*ga(r-1,j-1,q)*P(j-1,q)*
            pg(r-j,tuple(t-j for t in T if t>j),q))

# For arbitrary retained infinity S, a_k is its absolute Whitney number.
# Put V_k=P(d-k)*a_k, A=sum V_k. Write T_i for the conditional
# normalized i-cut count when the charged infinity flat has rank k.
# For k<i this is u_i=AG_i/P(d), independent of k.
# For k<i the two-cut count per unit V_k is AG_ij/P(d).
# For i<=k<j the j-cut multiplies the i-cut by u_j.
# For k>=j, in each rank-k interval put w_i=B_i-a, h=B_ij-B_i-B_j+a.
# At k=j take w_j=h=0. With b=B_i/A one obtains exactly
# M/A = (u_i*u_j-AG_ij/P(d))*sum_{k<i} V_k
#     + sum_{k>=j} P(d-k)*sum_{K} [(u_j-1)*(w_i(K)-(b-1)*a(K))
#                                    +(b-1)*w_j(K)-h(K)].
# Thus only the upper tail and its two-ascent flag h entry can hurt.
# By extending the order with deleted elements last, the ab-index
# deletion formula bounds each h(K) by the full projective h(K).
def data(r,i,j,q):
    d=r-1
    p=P(d,q)
    s,t,l=(ag(r,T,q) for T in ((i,),(j,),(i,j)))
    cap=[ga(d,k,q)*q**comb(k,2) for k in range(d+1)]
    H=[0]*(d+1)
    for k in range(j+1,d+1):
        H[k]=ga(d,k,q)*(pg(k,(i,j),q)-pg(k,(i,),q)-pg(k,(j,),q)+pg(k,(),q))
    wi=pg(r,(i,),q)-pg(r,(),q)
    return p,s,t,l,cap,H,wi

def coarse(r,i,j,q):
    d=r-1
    p,s,t,l,cap,H,wi=data(r,i,j,q)
    v=sum(cap[k]*P(d-k,q) for k in range(j,d+1))
    h=sum(H[k]*P(d-k,q) for k in range(j,d+1))
    # Integer lower bound for M*p^2/A.
    return p*(s*t-p*l)-(t-p)*wi*v-p*p*h

def diff(seq):
    c=[]
    while seq:
        c.append(seq[0])
        seq=[b-a for a,b in zip(seq,seq[1:])]
    return c

# Bound all a_k simultaneously at fixed n=|S|. Deleting a point
# contracts to between ceil((n-1)/q) and min(n-1,[d-1]_q) distinct points.
# Work with ambient characteristic polynomial, so a deletion need not span.
# Use the known values at both n=0 and n=[d]_q.
@cache
def whit(d,q):
    if not d:
        return [[1]],[[1]]
    low,high=whit(d-1,q)
    m=len(low)-1
    n=q*m+1
    cap=[ga(d,k,q)*q**comb(k,2) for k in range(d+1)]
    L=[[1]+[0]*d]
    U=[[1]+[0]*d]
    for v in range(n):
        L.append([1]+[L[-1][k]+low[(v+q-1)//q][k-1] for k in range(1,d+1)])
        U.append([1]+[U[-1][k]+high[min(v,m)][k-1] for k in range(1,d+1)])
    L[n]=cap[:]
    U[n]=cap[:]
    for v in reversed(range(n)):
        for k in range(1,d+1):
            L[v][k]=max(L[v][k],L[v+1][k]-high[min(m,v)][k-1])
            U[v][k]=min(U[v][k],U[v+1][k]-low[(v+q-1)//q][k-1])
    assert all(0<=a<=b for l,u in zip(L,U) for a,b in zip(l,u))
    assert all(a<=b for tab in (L,U) for v in range(n)
               for a,b in zip(tab[v],tab[v+1]))
    return L,U

def refine(r,i,j,q):
    d=r-1
    p,s,t,l,cap,H,wi=data(r,i,j,q)
    L,U=whit(d,q)
    weights=[P(d-k,q) for k in range(d+1)]
    # For any rank-k interval, a decreasing-block EL chain labels
    # an NBC basis: the last fundamental-support label for every
    # outside element is smaller than that element. For a fixed
    # NBC basis and cuts, the ordered blocks determine the chain.
    # This gives B_ij(K)<=multinomial(k;i,j-i,k-j)*a(K).
    # In fact h_ij(K) is bounded by the number of permutations of
    # each NBC basis with exactly the specified two ascents.
    def maxh(k,marks):
        def f(T):
            z,a=1,0
            for b in T+(k,):
                z*=comb(k-a,b-a)
                a=b
            return z
        return sum((-1)**(len(marks)-len(T))*f(T)
                   for t0 in range(len(marks)+1) for T in combinations(marks,t0))
    worst=None
    bad=[]
    for n,(lo,hi) in enumerate(zip(L,U)):
        Vlo=[x*y for x,y in zip(lo,weights)]
        Vhi=[x*y for x,y in zip(hi,weights)]
        Alo=sum(Vlo)
        # Upper bound for b-1 uses the lesser of the ambient flag h
        # and the lift from ranks at infinity.
        wu=sum(Vhi[:i])*Q(s-p,p)
        for k in range(i+1,d+1):
            wu+=weights[k]*min(hi[k]*maxh(k,(i,)),
                         ga(d,k,q)*(pg(k,(i,),q)-pg(k,(),q)))
        b=min(wi,wu)/Q(Alo)
        penalty=sum(weights[k]*min(H[k],hi[k]*maxh(k,(i,j))) for k in range(j+1,d+1))
        v=Q(s*t-p*l,p*p)*sum(Vlo[:i])-Q(t-p,p)*b*sum(Vhi[j:])-penalty
        if worst is None or v<worst[0]:
            worst=(v,n,Alo,b,sum(Vhi[j:]),penalty)
        if v<=0:
            bad.append(n)
    return worst,bad

for r in (5,6):
    for i,j in combinations(range(1,r-1),2):
        if j==i+1:
            continue
        deg=3*comb(r,2)
        for q0 in range(2,10):
            c=diff([coarse(r,i,j,q) for q in range(q0,q0+deg+3)])
            assert not any(c[deg+1:])
            while c and not c[-1]:
                c.pop()
            if c and min(c)>0:
                print("r,i,j",r,i,j,"arbitrary infinity certified for q >=",q0,
                      "coarse Newton degree/min/last",len(c)-1,min(c),c[-1],flush=True)
                break
        for q in range(2,q0):
            w,bad=refine(r,i,j,q)
            print(" small q",q,"worst lower bound for M/A, n, A_lo, w_i/A upper, tail, h-penalty",
                  w,"unresolved infinity sizes",bad,flush=True)
```
