```python
from math import factorial, prod

# Fix the deficit a=s-k, but certify inequalities for infinitely many s.
# G_a(s)=A(s,s-a) is a polynomial of degree 2a in the stable range.
# There L(s,s-a)=C_a(s)/G_a(s), C_a(s)=G_{a+1}(s+1)-G_{a+1}(s).
amax = 128
h = amax + 2
smax = 6*amax + 10
B = [[1]*(h+1), [1, 0] + [1]*(h-1)]
for s in range(1, smax):
    p, q = B[-2:]
    B.append([q[j] + ((2*s-1)*q[j-1] if j >= 1 else 0)
              + (q[j-2] - s*s*p[j-2] if j >= 2 else 0)
              for j in range(h+1)])

def parts(n, cap):
    if n == 0:
        yield ()
    for j in range(min(n,cap), 0, -1):
        for t in parts(n-j, j):
            yield (j,) + t

def tableaux(t):
    return factorial(sum(t)) // prod(
        t[i]-j + sum(x > j for x in t[i+1:])
        for i in range(len(t)) for j in range(t[i]))

# Independent RSK check of stable coefficients, including the first stable size.
for a in range(11):
    for s in range(max(1,2*a), max(1,2*a)+5):
        assert B[s][a] == sum(tableaux((s-a,)+t)**2 for t in parts(a,a))

def C(s,a):
    return B[s+1][a+1] - B[s][a+1]

def value(kind,s,a):
    if kind == "TP2":
        return B[s][a]*B[s+1][a] - B[s][a-1]*B[s+1][a+1]
    if kind == "column rate":
        return C(s,a-1)*B[s][a] - C(s,a)*B[s][a-1]
    return C(s+1,a+1)*B[s][a] - C(s,a)*B[s+1][a+1]

# Values of Delta^j H(base) are the exact coefficients of binom(s-base,j).
# Include one difference beyond the degree bound as a consistency check.
for kind in ("TP2", "column rate", "size rate"):
    pos = zero = neg = 0
    first_bad = None
    degrees = []
    first_cert = None
    for a in range(0 if kind == "size rate" else 1, amax+1):
        base, bound = {"TP2": (2*a+1, 4*a),
                       "column rate": (2*a+2, 4*a-1),
                       "size rate": (2*a+3, 4*a+3)}[kind]
        row = [value(kind,s,a) for s in range(base,base+bound+2)]
        cert = []
        while len(row) > 1:
            cert.append(row[0])
            row = [y-x for x,y in zip(row,row[1:])]
        assert row == [0]
        if first_cert is None:
            first_cert = (a,base,cert)
        degrees.append(max(j for j,v in enumerate(cert) if v))
        pos += sum(v > 0 for v in cert)
        zero += cert.count(0)
        neg += sum(v < 0 for v in cert)
        if first_bad is None:
            first_bad = next(((a,base,j,v) for j,v in enumerate(cert) if v < 0),None)
        assert cert[0] > 0
    print(kind, "Newton coefficients (+,0,-):", (pos,zero,neg),
          "first negative:",first_bad, "first certificate (a,base,coeffs):",first_cert,
          "degrees at first/last deficit:",(degrees[0],degrees[-1]))
```
