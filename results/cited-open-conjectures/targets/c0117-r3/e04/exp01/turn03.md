```python
from math import comb, factorial

# Rebuild the Gessel census independently, comparing actual counts rather
# than signs. Use s=xy and T_k(s)=sum_v F_k(v)s^v/(v!)^2. The matrix
# (d_x^i d_y^j I_0(2 sqrt(xy)))_{0<=i,j<k} has determinant T_k.
# Desnanot-Jacobi gives T_(k+1)T_(k-1)=T_k(sT_k')'-s(T_k')^2.
L = 406
facts = [factorial(v) for v in range(L+1)]
bin2, paired = [], []
for v in range(L+1):
    b = [comb(v, i) for i in range(v+1)]
    bin2.append([x*x for x in b])
    # Pair i and v+1-i on the RHS; the middle term, if any, vanishes.
    paired.append([(b[i]-(b[i-1] if i else 0))**2
                   for i in range(v//2+1)])

F = [[1]+[0]*L, [1]*L]
for k in range(1, 203):
    lo, cur = F[-2:]
    nxt = facts[:k+2]  # F_(k+1)(v)=v! for v<=k+1
    for v in range(k+2, L-k):
        rhs = sum(w*cur[i]*cur[v+1-i] for i,w in enumerate(paired[v]))
        bw = bin2[v]
        known = sum(bw[i]*lo[i]*nxt[v-i] for i in range(1, v+1))
        nxt.append(rhs-known)
    F.append(nxt)

assert all(F[2][v] == comb(2*v,v)//(v+1) for v in range(len(F[2])))

R = 128
B = [[1]*(R+1), [1,0]+[1]*(R-1)]
for v in range(1, 256):
    old, cur = B[-2:]
    B.append([cur[0], cur[1]+(2*v-1)*cur[0]] +
             [cur[i]+(2*v-1)*cur[i-1]+cur[i-2]-v*v*old[i-2]
              for i in range(2, R+1)])

def exact(v, a):
    k = v-a
    return F[k][v]-F[k-1][v]

count = 0
for v in range(1, 202):
    for a in range(v//2+1):
        assert exact(v,a) == B[v][a], (v,a)
        count += 1
print("Independent Gessel census: exact stable entries matched through v=201:", count)

for a in range(1, 129):
    assert exact(2*a,a) == B[2*a][a], a
print("Boundary v=2a: independent Gessel equality for every a=1..128")
print("Gessel P_(17,9):", exact(17,8))

def full(m, n, r):
    return sum(exact(m-1,i)*exact(n+1,r-i)-exact(m,i)*exact(n,r-i)
               for i in range(r+1))

for n, expected in (
    (201, 129472573388164179121819812416653662777124998701913728173509726556),
    (202, 281085741878909924310496687362148411444016683988397570232601067780),
):
    d = 201+n-17
    D = full(201,n,17)
    assert D == expected
    print("Gessel recomputation (m,n,d,D):",201,n,d,D)
```
