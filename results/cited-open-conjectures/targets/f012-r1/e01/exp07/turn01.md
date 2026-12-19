```python
from math import comb, factorial
from itertools import product, accumulate
from functools import cache

types = [
    ((1,1,1,1,1), 1), ((2,1,1,1), 10), ((2,2,1), 15),
    ((3,1,1), 20), ((3,2), 20), ((4,1), 30), ((5,), 24)
]
# (swap, number of nonidentity rotations without swap / net rotation with swap, weight)
planes = [(0,0,1), (0,1,4), (0,2,4), (1,0,3), (1,1,6)]
order = 18 * 120

def mul(a,b):
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:
                    out[i+j] += x*y
    return out

def stride(a,l):
    b = [0]*((len(a)-1)*l+1)
    b[::l] = a
    return b

def coeff(D,L,m):
    return sum(D[i]*L[m-i] for i in range(min(m,len(D)-1)+1))

@cache
def plane(N,s,h):
    # Triangle vertices (1,0),(0,1),(-1,-1): its shell of gauge n>0
    # has 3n lattice points. A nonidentity rotation fixes only the origin.
    shell = [1]+[3*n for n in range(1,N+1)]
    if not s:
        shells = [1]
        D = [1]
        for i in range(2):
            shells = mul(shells, [1] if i<h else shell)
            D = mul(D, [1,1,1] if i<h else [1,-2,1])
        L = list(accumulate((shells+[0]*N)[:N+1]))
    else:
        # Fixed pairs have equal gauges if the net rotation is trivial.
        L = [1 if h else 1+3*(k//2)*(k//2+1)//2 for k in range(N+1)]
        D = stride([1,1,1] if h else [1,-2,1], 2)
    return L,D

def block_data(q,cyc,s,N,interior=False):
    p = q//3
    D = [1]
    factors = []
    for l in cyc:
        w = 1 + (l*s % 2)
        b = q//w
        # (1-y^w)^b/(1-y)=(1-y^w)^(b-1)(1+...+y^(w-1)).
        num = stride([(-1)**i*comb(b-1,i) for i in range(b)], w)
        D = mul(D, stride(mul(num,[1]*w),l))
        factors.append((l,w,b))
    enlarged,old = [],[]
    for k in range(N+1):
        if interior and k==0:
            enlarged.append(0)
            old.append(0)
            continue
        residues = [1,0,0]
        old_count = 1
        for l,w,b in factors:
            a = []
            for j in range(3):
                n = k - (q if interior and j==0 else p*j)
                a.append(comb(n//w+b-1,b-1) if n>=0 and n%w==0 else 0)
            old_count *= a[0]
            residues = [
                sum(a[j]*residues[(r-l*j)%3] for j in range(3))
                for r in range(3)
            ]
        enlarged.append(residues[0])
        old.append(old_count)
    return D,enlarged,old

def test(q):
    p = q//3
    d = 5*q-1
    N = d+1
    focus = 4*q+1
    expected_top = N-2*p
    totals = [0]*(N+1)
    totals_old = [0]*(N+1)
    id_new = id_old = check = None
    focus_rows = []
    for cyc,size in types:
        row = []
        for s in (0,1):
            B,L,O = block_data(q,cyc,s,N)
            _,I,_ = block_data(q,cyc,s,q,interior=True)
            for ss,h,weight in planes:
                if ss != s:
                    continue
                Q,A = plane(N,s,h)
                D = mul(mul([1,-1],A),B)
                assert len(D)==N+1
                E = [a*b for a,b in zip(Q,L)]
                Eold = [a*b for a,b in zip(Q,O)]
                H = [coeff(D,E,m) for m in range(N+1)]
                Hold = [coeff(D,Eold,m) for m in range(N+1)]
                # Independent check of the entire new tail via reciprocity:
                # strict interior of kQ means total (integer) gauge <= k-1.
                Eint = [0]+[Q[k-1]*I[k] for k in range(1,q+1)]
                assert all(coeff(D,Eint,k)==H[N-k] for k in range(q+1))
                for m in range(N+1):
                    totals[m] += size*weight*H[m]
                    totals_old[m] += size*weight*Hold[m]
                row.append(H[focus])
                if cyc==(1,1,1,1,1) and (s,h)==(0,0):
                    id_new,id_old = H,Hold
                if cyc==(3,2) and (s,h)==(1,1):
                    check = (Hold[p+1],H[p+1],H[p+1]-Hold[p+1])
        focus_rows.append(row)

    assert check[2]==-comb(p+q-1,q-1)
    assert all(x%order==0 for x in totals+totals_old)
    mult = [x//order for x in totals]
    oldmult = [x//order for x in totals_old]
    assert sum(id_new)==81*9*factorial(d)//(factorial(4)*factorial(q-1)**5)
    assert sum(id_new)==81*sum(id_old)
    assert max(i for i,v in enumerate(id_new) if v)==expected_top
    assert max(i for i,v in enumerate(id_old) if v)==4*q
    support = [m for m,x in enumerate(id_new) if x]
    bad = [m for m in support if mult[m]==0]
    print(f"q={q} d={d} old_top={4*q} new_top={expected_top} "
          f"supported_degrees={len(support)} zero_trivial={bad} "
          f"negative_multiplicities={sum(x<0 for x in mult)}")
    print("  (3,2), swap, net nonidentity at p+1: old,new,delta =",check)
    print("  first new degree (m,identity,character_sum,trivial) =",
          (focus,id_new[focus],totals[focus],mult[focus]))
    print("  minimum trivial multiplicity above old support (value,degree) =",
          min((mult[m],m) for m in range(focus,expected_top+1)))
    if q==6 or bad:
        print("  first new degree rows (S5 type; plane weights 1,4,4,3,6):")
        for (cyc,size),row in zip(types,focus_rows):
            print("   ",cyc,size,row)
        print("  new tail (m,identity,character_sum,trivial) =",
              [(m,id_new[m],totals[m],mult[m]) for m in range(focus,expected_top+1)])
        print("  trivial multiplicities by degree from 0 =",mult[:expected_top+1])
        print("  trivial multiplicity changes at p and p+1 =",
              [(m,mult[m]-oldmult[m]) for m in (p,p+1)])

for q in (6,12,18,24,30,36):
    test(q)
```
