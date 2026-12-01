```python
from math import comb, prod

# Type labels i=2 and j=4 mean the entire first and second layers.
T = sorted([(i+j+k,i,j,k) for i in range(3) for j in range(4-i)
            for k in range(3)] + [(4+k,2,4,k) for k in range(2)])
edges = [[(n,i,j,k) for n,(r,i,j,k) in enumerate(T)
          if r<R and i<=I and j<=J and k<=K] for R,I,J,K in T]
stable = [[31^s for s in range(16) if not s&(s<<1) and s.bit_count()==d]
          for d in range(3)]

def scaled_gamma(q,u,v):
    # Store w(t) times each chain count, with w=P_min(i,1)*P_min(j,3).
    P = [prod(q**h-1 for h in range(1,d+1)) for d in range(4)]
    E = P[1]*P[3]
    X,Y = 1+u,1+v
    def layer(s,t,full,cap,Z):
        ds,dt=min(s,cap),min(t,cap)
        if t==full:
            return P[dt]//P[ds]
        return (P[t]//(P[s]*P[t-s]))*prod(q**(3-h)*Z-1 for h in range(s,t))
    L1={(s,t):layer(s,t,2,1,X) for t in range(3) for s in range(t+1)}
    L2={(s,t):layer(s,t,4,3,Y) for t in range(5) for s in range(t+1)}
    flags=[]
    f=[0]*32
    for (R,I,J,K),ee in zip(T,edges):
        c={}
        if R==0:
            c[0]=1
        else:
            bit=1<<(R-1)
            twist1=q**(3-I)*X if I<2 else 1
            twist2=1 if J==4 else q**(3-J)*Y*twist1
            for n,i,j,k in ee:
                m=L1[i,I]*L2[j,J]*twist1**(J-j)*twist2**(K-k)
                if k==0 and K==1:
                    m*=q+1
                for s,val in flags[n].items():
                    c[s|bit]=c.get(s|bit,0)+m*val
        scale=E//(P[min(I,1)]*P[min(J,3)])
        for s,val in c.items():
            f[s]+=scale*val
        flags.append(c)
    for bit in (1,2,4,8,16):
        for s in range(32):
            if s&bit:
                f[s]-=f[s^bit]
    return tuple(sum(f[s] for s in group) for group in stable)

def differences(xs):
    col=[]
    while xs:
        col.append(xs[0])
        xs=[b-a for a,b in zip(xs,xs[1:])]
    return col

assert scaled_gamma(2,0,0)==tuple(21*z for z in (77594624,379866624,210758792))
def uv_coeffs(q):
    # Gamma has bidegree <=(5,5); extend via Newton before squaring.
    G=[[scaled_gamma(q,u,v) for v in range(6)] for u in range(6)]
    vals=[[[0]*11 for _ in range(11)] for _ in range(3)]
    for k in range(3):
        along_v=[differences([g[k] for g in row]) for row in G]
        N=[differences([row[j] for row in along_v]) for j in range(6)]
        for u in range(11):
            a=[sum(comb(u,i)*n[i] for i in range(6)) for n in N]
            for v in range(11):
                vals[k][u][v]=sum(comb(v,j)*a[j] for j in range(6))
    if q in (2,7,43):
        assert tuple(A[10][9] for A in vals)==scaled_gamma(q,10,9)
    dv=[differences([vals[1][u][v]**2-4*vals[0][u][v]*vals[2][u][v]
                     for v in range(11)]) for u in range(11)]
    return [t for j in range(11) for t in differences([row[j] for row in dv])]

# Clearing E=(q-1)*prod_{h=1}^3(q^h-1) costs degree 7.
# Gaussian numerators cost <=3*(1+3); twists <=3*3+6*2;
# the third-layer Gaussian costs <=1. Thus deg_q(E*gamma)<=41.
rows=[uv_coeffs(q) for q in range(2,87)]
blocks=[differences(list(col)) for col in zip(*rows)]
assert all(c[83:]==[0,0] for c in blocks)
nz=[(h,i,j,blocks[11*j+i][h]) for j in range(11) for i in range(11)
    for h in range(83) if blocks[11*j+i][h]]
neg=[t for t in nz if t[-1]<0]
print("Newton coefficients of E^2*D in (q-2,u,v):",
      "nonzero",len(nz),"negative",len(neg),"max degrees",
      [max(t[k] for t in nz) for k in range(3)])
print("constant",blocks[0][0],"smallest nonzero",min(nz,key=lambda t:t[-1]))
print("first negative entries",neg[:5])
print("degree in q for each u-index at v-index 0,5,10:",
      [[max(h for h in range(83) if blocks[11*j+i][h]) for i in range(11)]
       for j in (0,5,10)])
```
