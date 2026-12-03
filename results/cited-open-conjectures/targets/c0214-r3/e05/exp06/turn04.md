```python
from fractions import Fraction
from math import comb, factorial, lcm

def generic(m, a, w, q):
    u, b = a+m, m+w+3-q
    return Fraction(4*factorial(u+3)*factorial(b)*(u+3*b+7),
                    factorial(u+b+5))

def choose(n, j):
    return comb(n, j) if 0 <= j <= n else 0

def derivative(v):
    # Lagrange differentiation at 0 on the consecutive nodes 0,...,n.
    n = len(v)-1
    den = lcm(*range(1, n+1))
    return Fraction(sum((-1)**(k-1)*comb(n,k)*(den//k)*(v[k]-v[0])
                        for k in range(1,n+1)), den)

def exceptional(a, w):
    # m=1, q=3. All fixed-start cofactors leave columns (0,j,a+3,a+4).
    # B is their signed combination in the second free column.
    c, d = w-2, a+w+2
    sign = (-1)**a
    weights = [(-1)**(h-1)*(2*choose(w+h-3,h-1)-choose(w+h-4,h-2))
               for h in range(1,a)]
    n = 2*d+5
    aa = bb = cc = dd = 0
    ab = ac = ad = bc = bd = cd = 0
    vals = []
    for z in range(n+4):
        x = z+c
        A = choose(x,d)
        B = choose(z,3)-choose(z,2)-choose(z+1,5)
        e = w+3
        v = choose(x,e)
        for h in range(min(a-1,max(0,x-e+1))):
            B += weights[h]*v
            v = v*(x-e)//(e+1)
            e += 1
        B *= sign
        ab += A*bb-B*aa
        ac += A*cc-z*aa
        ad += A*dd-aa
        bc += B*cc-z*bb
        bd += B*dd-bb
        cd += z*dd-cc
        aa += A
        bb += B
        cc += z
        dd += 1
        if z >= 2:
            vals.append(ab*cd-ac*bd+ad*bc)
    assert len(vals)==n+2 and vals[0]==0
    assert sum((-1)**k*comb(n+1,k)*v for k,v in enumerate(vals))==0
    return derivative(vals[:-1])

known = {(2,5):Fraction(9676,14549535), (3,3):Fraction(5249,3063060),
         (4,3):Fraction(8363,8314020)}
for (a,w),ans in known.items():
    assert exceptional(a,w)==ans

heights = [*range(1,17),20,25,32,48,64,96,128]
widths = [*range(3,18),20,25,32,48,64,96,128]
data = {}
for a in heights:
    for w in widths:
        x = exceptional(a,w)
        ratio = x/generic(1,a,w,3)
        data[a,w] = (x,ratio)
        if x<=0:
            print("NONPOSITIVE", (1,a,w,3), "slope", x, flush=True)
print("exceptional grid", len(data), "positive", sum(x>0 for x,r in data.values()))
for name,i in [("slope",0),("ratio to generic",1)]:
    lo=min(data,key=lambda p:data[p][i])
    hi=max(data,key=lambda p:data[p][i])
    print("extreme",name,"min",lo,data[lo][i],"max",hi,data[hi][i])
for w in (3,4,5,8,16,32,64,128):
    print("w",w,"ratios for a=1,2,4,8,16,32,64,128",
          [round(float(data[a,w][1]),9) for a in (1,2,4,8,16,32,64,128)])
print("exceptional versus generic, less/equal/greater",
      [sum((r>1)-(r<1)==s for x,r in data.values()) for s in (-1,0,1)])
```

