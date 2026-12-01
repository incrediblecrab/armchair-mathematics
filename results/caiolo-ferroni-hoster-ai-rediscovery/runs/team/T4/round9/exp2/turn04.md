```python
from functools import cache
from fractions import Fraction
from math import comb, lcm, prod
from sympy import primerange

@cache
def gaussian(n, k, q):
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1, q) + q**k * gaussian(n-1, k, q)

@cache
def above(n, j, k, q):
    if j:
        return gaussian(n-j, k-j, q)
    return 1 if k == 0 else q**(n-k)*gaussian(n-1, k-1, q)

def size(k, q):
    return q**(k-1) if k else 0

@cache
def inside(s, j, u, k, q):
    # Supersets of a fixed (s,j)-subset, of size u, spanning a fixed
    # rank-k flat containing it. Subtract by the unique smaller closure.
    return comb(size(k,q)-s, u-s) - sum(
        above(k,j,h,q)*inside(s,j,u,h,q) for h in range(j,k)
    )

@cache
def states(a,b,q):
    lev = [[] for _ in range(a+b)]
    for i in range(a):
        for j in range(b+1):
            for s in range(j,min(j+a-i,size(j,q)+1)):
                lev[i+s].append((i,s,j))
    for k in range(b):
        lev[a+k].append((a,0,k))
    return lev

def flags_gamma(a,b,p,q):
    r = a+b
    lev = states(a,b,q)
    def jump(old,new):
        i,s,j = old
        h,u,k = new
        if k<j:
            return 0
        if h==a:
            return above(b,j,k,q)
        if i>h or s>u:
            return 0
        return above(a,i,h,p)*above(b,j,k,q)*inside(s,j,u,k,q)
    links = {(i,k): [[(h,n) for h,y in enumerate(lev[k]) if (n:=jump(x,y))]
                      for x in lev[i]]
             for k in range(1,r) for i in range(k)}
    chains, counts = [[1]], [1]
    full = 2**(r-1)-1
    for m in range(1,full+1):
        k = m.bit_length()
        prev = m ^ (1<<(k-1))
        v = [0]*len(lev[k])
        for z,row in zip(chains[prev],links[prev.bit_length(),k]):
            for h,n in row:
                v[h] += z*n
        chains.append(v)
        counts.append(sum(v))
    for i in range(r-1):
        bit=1<<i
        for m in range(full+1):
            if m&bit:
                counts[m]-=counts[m^bit]
    g=[0]*((r-1)//2+1)
    for s in range(1<<(r-2)):
        if not s&(s<<1):
            g[s.bit_count()]+=counts[full^s]
    return tuple(g)

@cache
def interpolation(nodes):
    # Columns: monomial coefficients of the Lagrange basis, scaled by D.
    dens = [prod(x-y for y in nodes if y!=x) for x in nodes]
    D = lcm(*map(abs,dens))
    cols = []
    for x,den in zip(nodes,dens):
        f = [D//den]
        for y in nodes:
            if x!=y:
                f = [s-y*t for s,t in zip([0]+f,f+[0])]
        cols.append(f)
    return D, list(zip(*cols))

primes = list(primerange(2,160))
for a,b in [(3,3),(3,4),(4,3),(4,5),(5,4)]:
    r=a+b
    d=(r-1)//2
    # A left flag has degree <= binom(a,2). On the right, a final
    # proper subset of rank j>=1 and size s contributes degree at most
    # j(b-j)+s(j-1)+binom(b-j,2), with s<=a+j-1.
    P = primes[:comb(a,2)+1]
    Q = primes[:(r-1)*(b-1)+1]
    A,U = interpolation(tuple(p-2 for p in P))
    B,V = interpolation(tuple(q-2 for q in Q))
    den=A*B
    samples=[[flags_gamma(a,b,p,q) for q in Q] for p in P]
    tmp=[[[sum(c*row[j][h] for c,row in zip(w,samples)) for h in range(d+1)]
          for j in range(len(Q))] for w in U]
    coeff={(i,j):tuple(sum(c*t[h] for c,t in zip(w,row)) for h in range(d+1))
           for i,row in enumerate(tmp) for j,w in enumerate(V)}
    for p,q in [(256,256),(8,25),(64,2)]:
        value=[sum((p-2)**i*(q-2)**j*g[h] for (i,j),g in coeff.items())
               for h in range(d+1)]
        assert value==[den*z for z in flags_gamma(a,b,p,q)]

    cuts={2:[3],3:[5,1],4:[15,3,Fraction(1,2)]}[d]
    cuts=[1/Fraction(k) for k in cuts]
    columns=[("G(0)",[1]+[0]*d)]
    for j,x in enumerate(cuts,1):
        n,m=x.numerator,x.denominator
        columns.append((str(-x),[(-1)**j*(-n)**i*m**(d-i) for i in range(d+1)]))
    columns.append(("leading",[0]*d+[1]))
    print((a,b),"independent flag interpolation mesh",len(P),len(Q),
          "G(2,2)",samples[0][0],flush=True)
    for label,w in columns:
        f={k:sum(z*c for z,c in zip(g,w)) for k,g in coeff.items()}
        assert min(f.values())>=0 and f[0,0]>0
        nonzero=[z for z in f.values() if z]
        print(" ",label,"(terms, min nonzero coeff, constant)",
              len(nonzero),str(Fraction(min(nonzero),den)),str(Fraction(f[0,0],den)))
    if d==2:
        from collections import defaultdict
        D=defaultdict(int)
        for (i,j),g in coeff.items():
            for (k,l),h in coeff.items():
                D[i+k,j+l]+=g[1]*h[1]-4*g[0]*h[2]
        nz=[z for z in D.values() if z]
        assert min(nz)>0
        print("  discriminant",len(nz),str(Fraction(min(nz),den**2)),
              str(Fraction(D[0,0],den**2)))
```
