```python
import gzip, json, time
from collections import Counter
from fractions import Fraction
from functools import reduce
from math import comb, gcd, lcm, ceil, floor
from operator import or_
from sympy import Poly, Symbol, ZZ

X = Symbol("g")
start = time.monotonic()

def powers(c):
    # Descending coefficients of n! times the Newton polynomial.
    n = len(c) - 1
    p, scale = [c[-1]], 1
    for j in reversed(range(n)):
        scale *= j + 1
        p = ([p[0]] + [b-j*a for a,b in zip(p,p[1:])]
             + [scale*c[j]-j*p[-1]])
    content = gcd(*p)
    return [v//content for v in p]

def modular_squarefree(p, prime=65537):
    n = len(p)-1
    if n <= 1:
        return True
    a = [v % prime for v in p]
    if not a[0]:
        return False
    b = [(n-i)*a[i] % prime for i in range(n)]
    while len(b) > 1:
        inv = pow(b[0], -1, prime)
        steps = len(a)-len(b)+1
        for i in range(steps):
            t = a[i]*inv % prime
            if t:
                for j in range(1,len(b)):
                    a[i+j] = (a[i+j]-t*b[j]) % prime
        rem = a[steps:]
        k = next((i for i,v in enumerate(rem) if v), len(rem))
        a,b = b,rem[k:]
    return len(b) == 1

def variations(row):
    last = count = 0
    for v in row:
        if v:
            sign = 1 if v > 0 else -1
            count += (last != 0 and last != sign)
            last = sign
    return count

def positive_roots(p, tight):
    # x=t/(1-t); apply Descartes in Bernstein form on dyadic t intervals.
    n = len(p)-1
    choose = [comb(n,j) for j in range(n+1)]
    scale = lcm(*choose)
    row = [a*(scale//b) for a,b in zip(reversed(p),choose)]
    todo, roots = [(row,0,1)], []
    while todo:
        row,k,D = todo.pop()
        v = variations(row)
        if not v:
            continue
        if (v == 1 and k and k+1 < D and row[0] and row[-1]
                and (not tight or 4*D <= (D-k)*(D-k-1))):
            roots.append((Fraction(k,D-k),Fraction(k+1,D-k-1)))
            continue
        common = reduce(or_,row)
        shift = (common & -common).bit_length()-1
        if shift:
            row = [z >> shift for z in row]
        left, right = [row[0]<<n], [row[-1]<<n]
        for j in reversed(range(n)):
            row = [a+b for a,b in zip(row,row[1:])]
            left.append(row[0]<<j)
            right.append(row[-1]<<j)
        if row[0] == 0:
            z = Fraction(2*k+1, 2*D-2*k-1)
            roots.append((z,z))
        todo.append((left,2*k,2*D))
        todo.append((right[::-1],2*k+1,2*D))
    return roots

def evalsign(p,x):
    a,b = x.numerator,x.denominator
    v,scale = p[0],1
    for z in p[1:]:
        scale *= b
        v = v*a+z*scale
    return (v>0)-(v<0)

for r,name in [(5,"paired_r5_alss9rrs.json.gz"),(6,"paired_r6_mxur08zo.json.gz")]:
    d = comb(r,2)
    with gzip.open(name,"rt") as f:
        data = json.load(f)
    for s in (0,1):
        stats = Counter()
        for ss,m,u,c in data:
            if ss != s:
                continue
            h = 0
            while True:
                J = tuple(k+h*(s+k//2) for k in range(r))
                if d+sum(J)-r+int(J[0]==0) >= m:
                    break
                h += 1
            assert c[:h] == [0]*h and c[h:] and min(c[h:])>0
            stats["maximum first positive gap"] = max(stats["maximum first positive gap"],h)
            p = powers(c)
            assert p[0]>0
            radical = p if modular_squarefree(p) else [
                int(v) for v in Poly.from_list(p,X,domain=ZZ).sqf_part().all_coeffs()]
            n = len(radical)-1
            refl = [z if (n-i)%2==0 else -z for i,z in enumerate(radical)]
            roots = [(-b,-a) for a,b in positive_roots(refl,False)]
            if radical[-1]==0:
                roots.append((Fraction(0),Fraction(0)))
            roots += positive_roots(radical,True)
            roots.sort()
            stats["distinct real roots summed over polynomials"] += len(roots)
            prev = None
            for lo,hi in roots:
                if prev is None:
                    sign = (-1)**(len(p)-1)
                else:
                    assert prev[1] <= lo
                    sign = evalsign(p,(prev[1]+lo)/2)
                    assert sign
                if sign < 0:
                    stats["negative open intervals"] += 1
                    if hi > 0:
                        stats["negative intervals reaching positive reals"] += 1
                        first = 0 if prev is None else max(0,floor(prev[0])+1)
                        for g in range(first,ceil(hi)):
                            stats["integer tests in outer enclosures"] += 1
                            assert evalsign(p,Fraction(g))>=0, ("candidate",r,s,g,m,u)
                prev = (lo,hi)
            # To the right of the last root the leading coefficient is positive.
            stats["polynomials certified"] += 1
            if m==3*d and u==m//2:
                print("top split",r,s,"positive starting at",h,
                      "nonnegative real root enclosures",
                      [(str(a),str(b)) for a,b in roots if a>=0],flush=True)
            if time.monotonic()-start > 260:
                print("TIME LIMIT after",r,s,m,u,dict(stats),flush=True)
                raise SystemExit
        print("COMPLETE",r,s,dict(stats),"seconds",round(time.monotonic()-start,1),flush=True)
```
