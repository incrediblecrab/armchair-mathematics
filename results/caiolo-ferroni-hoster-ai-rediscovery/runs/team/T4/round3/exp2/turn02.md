```python
from itertools import product, combinations
from math import comb, factorial
from fractions import Fraction
import numpy as np

def symbolic_gamma(k, j):
    c, r = 2*k, 4*k
    pairs = [(i,l,3*k+(j if (i,l)==(2,3) else 0))
             for i,l in combinations(range(4),2)]
    def rank(a):
        return min(r, sum(a)-max(0,max(a[i]+a[l]-v for i,l,v in pairs)))
    flat = {}
    for a in product(range(c+1), repeat=4):
        p = rank(a)
        if all(v==c or rank(a[:i]+(v+1,)+a[i+1:])>p for i,v in enumerate(a)):
            flat[a] = p

    # Direct flag-h inversion (Theorem 4.9): a chain of internal ranks T
    # has weight (-1)^(r-1-|T|) times the independence polynomial at -t
    # of the path on [r-2] with T removed. Each gap contributes separately.
    def weight(gap, last):
        n = max(0, gap-1-int(last))
        return [(-1)**(gap-1+h)*comb(n+1-h,h) for h in range((n+1)//2+1)]

    # Axis i indexes binom(n_i,u_i), where n_i is the full block size.
    # A proper-to-whole transition in a chain introduces this basis
    # factor exactly once. Otherwise the incidence has constant weight.
    F = {}
    boolF = [[1]]
    for s in range(1,r):
        b = [0]*(s//2+1)
        for p,a in enumerate(boolF):
            for h,w in enumerate(weight(s-p,False)):
                for l,v in enumerate(a):
                    b[h+l] += comb(s,p)*w*v
        boolF.append(b)
    for b,s in sorted(flat.items(), key=lambda e:e[1]):
        if c not in b:
            assert s==sum(b)
            F[b] = np.array(boolF[s],dtype=object).reshape((1,1,1,1,-1))
            continue
        last = s==r
        shape = tuple(c if v==c else 1 for v in b)
        sums = {}
        for a in product(*(range(v+1) for v in b)):
            if a==b or a not in flat:
                continue
            p = flat[a]
            if p not in sums:
                sums[p] = np.zeros(shape+(p//2+1,),dtype=object)
            key, m = [], 1
            for v,w in zip(a,b):
                if v<c and w==c:
                    key.append(slice(v,v+1))
                else:
                    key.append(slice(None))
                    m *= comb(w,v)
            sums[p][tuple(key)] += m*F[a]
        result = np.zeros(shape+((s-int(last))//2+1,),dtype=object)
        for p,arr in sums.items():
            for h,w in enumerate(weight(s-p,last)):
                result[...,h:h+arr.shape[-1]] += w*arr
        F[b] = result
    return F[(c,)*4], len(flat)

def monomial_tensor(T,c):
    # After substituting n_i=c+z_i, clear all four denominators exactly.
    M = np.zeros((c,c),dtype=object)
    coef = [1]
    for u in range(c):
        M[:u+1,u] = [v*(factorial(c-1)//factorial(u)) for v in coef]
        coef = [a+(c-u)*b for a,b in zip([0]+coef,coef+[0])]
    for i in range(4):
        T = np.moveaxis(np.tensordot(M,T,axes=(1,i)),0,i)
    return T

def parameter_value(T,ns):
    for n in ns:
        T = np.tensordot(np.array([comb(n,u) for u in range(T.shape[0])],
                                  dtype=object),T,axes=(0,0))
    return T.tolist()

def evaluated(rows,a):
    n,b,d = a.numerator,a.denominator,rows.shape[-1]-1
    return rows @ np.array([(-n)**i*b**(d-i) for i in range(d+1)],dtype=object)

def sign_test(P,cuts):
    allrows = P.reshape(-1,P.shape[-1])
    rows = allrows[np.any(allrows!=0,axis=1)]
    vals = [rows[:,0]]
    vals += [(-1)**i*evaluated(rows,a) for i,a in enumerate(cuts,1)]
    vals += [rows[:,-1]]
    return (len(rows),[(sum(v<0 for v in a),sum(v==0 for v in a),min(a)) for a in vals],
            all(a[0]>0 and min(a)>=0 for a in vals))

for k,den in [(2,[32,2]),(3,[256,16,4,1])]:
    c = 2*k
    cuts = [Fraction(1,v) for v in den]
    polys = []
    for j in range(k+1):
        T,nt = symbolic_gamma(k,j)
        P = monomial_tensor(T,c)
        assert np.array_equal(P[0,0,0,0],np.array(parameter_value(T,[c]*4),dtype=object)*factorial(c-1)**4)
        print("k,j,flats",k,j,nt,"G at CD+8",parameter_value(T,[c,c,c+8,c+8]),flush=True)
        supp,diag,ok = sign_test(P,cuts)
        print("orthant",k,j,"nonzero monomials",supp,"all cuts pass",ok,
              "(negative count, zero count) per signed cut/leading",
              [a[:2] for a in diag],flush=True)
        if polys:
            diff = P-polys[-1]
            coords = np.argwhere(np.any(diff!=0,axis=-1)).tolist()
            print("defect increment: exponent maxima per block",
                  [max(e[h] for e in coords) for h in range(4)],
                  "negative gamma-coefficient count",int(np.sum(diff<0)),flush=True)
        polys.append(P)
    rows = np.concatenate([P.reshape(-1,P.shape[-1]) for P in polys])
    rows = rows[np.any(rows!=0,axis=1)]
    if not all(sign_test(P,cuts)[-1] for P in polys):
        grid = sorted({Fraction(2)**e*Fraction(m,8) for e in range(-20,8) for m in range(8,16)})
        picks = []
        for i in range(1,rows.shape[1]-1):
            good = [a for a in grid if (not picks or a>picks[-1])
                    and min((-1)**i*evaluated(rows,a))>0]
            if not good:
                break
            runs = [good[0]]
            for a in good[1:]:
                if a>2*runs[-1]:
                    break
                runs.append(a)
            picks.append(runs[len(runs)//2])
        print("alternative strict cuts",list(map(str,picks)),flush=True)
    elif min(rows[:,0])>0:
        margins = [min(Fraction((-1)**i*v,a.denominator**(rows.shape[1]-1)*row[0])
                       for v,row in zip(evaluated(rows,a),rows)) for i,a in enumerate(cuts,1)]
        margins.append(min(Fraction(row[-1],row[0]) for row in rows))
        print("four independent sizes: common exact normalized margins",
              k,list(map(str,margins)),flush=True)
```
