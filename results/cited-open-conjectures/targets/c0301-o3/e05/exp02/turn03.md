```python
# Turn 2 certified that H_t = V5_t - J_{<10,t} is annihilated by
# P(E) = product_{s>=10}(E-q^s)^r[s], of order 77, with r[10]=3.
# Subtracting (t+1+2a)*q^(10t+11) preserves this recurrence.
# The coefficient of E^(77-j) in P is divisible by q^(10j).
# Hence 77 consecutive residuals vanishing THROUGH degree 10t+11
# certify the same vanishing for every subsequent t, by induction.

first, order = 32, 77
last = first + order - 1
w = list(range(2, 11, 2)) + list(range(1, 10, 2)) + list(range(2, 11, 2))
pred = [0]*15
for j in range(5):
    pred[5+j] = (1 << j) | ((1 << (j-1)) if j else 0)
    pred[10+j] = (1 << (5+j)) | ((1 << (6+j)) if j < 4 else 0)
S = [s for s in range(1 << 15)
     if all(not (s & p) or s & (1 << v) for v,p in enumerate(pred))]
idx = {s:i for i,s in enumerate(S)}
cost = [sum(w[v] for v,p in enumerate(pred) if s & (1 << v) and not (s & p))
        for s in S]
edges = [[(i,idx[s | (1 << v)]) for i,s in enumerate(S)
          if not s & (1 << v) and (s | (1 << v)) in idx] for v in range(15)]
low = [(i,i*i+j*j,(-1 if (i+j)%2 else 1))
       for i in range(-3,4) for j in range(-3,4) if i*i+j*j < 10]

# Absolute coefficient bound: at most (last+1)^15 arrays, multiplier
# l1 norm <= 2^15, plus the small lattice sum and the affine target.
B = ((1 << 15)*(last+1)**15 + len(low) + last+3).bit_length()+1
cap = (1 << (B*(10*last+12)))-1
mid = 1 << 5

def certify(a):
    p = [(1 << (B*(c-int(bool(a and s & mid and not s & pred[5])))))
         if not a or s & mid else 0 for s,c in zip(S,cost)]
    zeros = 0
    for t in range(1,last+1):
        if t >= first:
            d = 10*t+11
            raw = sum(v for s,v in zip(S,p) if not a or not s & mid)
            V = raw
            for k in w:
                V -= V << (B*k)
            Jlow = sum(sign << (B*((t+2)*c-(2*a+1)*i)) for i,c,sign in low)
            residual = V-Jlow-((t+1+2*a) << (B*d))
            mod = 1 << (B*(d+1))
            if residual % mod:
                least = ((abs(residual) & -abs(residual)).bit_length()-1)//B
                print("failed moving-precision certificate:",a,t,d,least,flush=True)
                return
            zeros += 1
            if t in (first,last):
                print("profile, degree, raw coefficient, normalized coefficient:",
                      (a,t-2*a,a),d,(raw >> (B*d)) % (1 << B),
                      t+1+2*a,flush=True)
        if t < last:
            for pairs in edges:
                for lo,hi in pairs:
                    p[lo] += p[hi]
            p = [(x << (B*c)) & cap for x,c in zip(p,cost)]
    print("endpoint, certified initial residuals, range:",a,zeros,(first,last),flush=True)
    print("all-t diagonal GF (including z^32): z^32*(%d-%d*z)/(1-z)^2"
          % (first+1+2*a,first+2*a),flush=True)

for a in (0,1):
    certify(a)
```
