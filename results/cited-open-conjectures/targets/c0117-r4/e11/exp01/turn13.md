```python
from collections import Counter, defaultdict
from math import comb

# Compute every first-hit group from bounded-width permutation counts alone.
# In column-height coordinates put w=k-1. Let m_j(l) count pairs consisting
# of a tableau of size l, width <=w, and a tableau whose shape adds a vertical
# j-strip to its column-height partition, still of length <=w. Thus m_0=F_w.
#
# The signed cofactors of rows i=w,...,1 of the Gessel kernel
# K_ij(z)=sum_t z^t/(t! (t+i-j)!), columns j=w,...,0, have coefficients
# (-1)^j m_j(l)/(l!(l+j)!). This follows by Cauchy-Binet and vertical Pieri.
# For the marked first hit, use K_ij(u+v) for those rows and K_1j(v) as
# the last row: before the marked step only the top w particles can move.
# The forbidden intermediate coordinate 1 duplicates that last row.
# Extracting u^(r-1)v^(s-r) gives the binomial transform below.
S, K = 120, 23
T = S+K+2
C = [[comb(n,i) for i in range(n+1)] for n in range(T+1)]
E = [[x*(x-(row[i-1] if i else 0)) for i,x in enumerate(row)] for row in C]
F = [[1]+[0]*T, [1]*(T+1)]
for w in range(1,K):
    old,cur = F[-2:]
    nxt = []
    for n in range(len(cur)-1):
        a = sum(e*cur[i]*cur[n+1-i] for i,e in enumerate(E[n]) if e)
        nxt.append(a-sum(C[n][i]**2*old[i]*nxt[n-i] for i in range(1,n+1)))
    F.append(nxt)
assert all(F[2][s]==comb(2*s,s)//(s+1) for s in range(S+3))

H = {1:[[0] if not s else [0,1]+[0]*(s-1) for s in range(S+2)]}
for w in range(1,K):
    blocks = [[0]]
    m = [F[w]]+[[0]*(S+2) for _ in range(w)]
    for s in range(1,S+2):
        b = []
        for l in range(s):
            j = s-l
            partial = sum((-1)**i*C[s][l+i]*m[i][l]
                          for i in range(min(j-1,w)+1))
            if j<=w:
                # Duplicate row i=j: sum_{t<=l} C(l,t)b[t]=0, l=s-j.
                val = -sum(x*y for x,y in zip(C[l],b))
                m[j][l] = (-1)**j*(val-partial)
                assert m[j][l]>=0
            else:
                val = partial
            b.append(val)
        assert m[1][s-1]==F[w][s]
        line = [0]+[sum(t*x for t,x in zip(C[s-r],reversed(b)))
                    for r in range(1,s+1)]
        assert min(line)>=0 and not any(line[:w+1])
        assert sum(line)==F[w+1][s]-F[w][s]
        blocks.append(line)
    H[w+1]=blocks

# Verify the full distribution independently by matching tableau endpoints.
tab = {():1}
marked = {}
for s in range(1,16):
    t = defaultdict(int)
    e = defaultdict(lambda:defaultdict(int))
    for p,f in tab.items():
        dest = p+(1,)
        t[dest]+=f
        e[dest][s]+=f
        for i,x in enumerate(p):
            if not i or x<p[i-1]:
                dest=p[:i]+(x+1,)+p[i+1:]
                t[dest]+=f
                for r,z in marked[p].items():
                    e[dest][r]+=z
    totals=defaultdict(Counter)
    for p,f in t.items():
        for r,z in e[p].items():
            totals[len(p)][r]+=f*z
    assert all(H[k][s]==[totals[k][r] for r in range(s+1)] for k in totals)
    tab,marked=t,e

stats=defaultdict(Counter)
first={}
def record(name,z,key):
    stats[name][(z>0)-(z<0)]+=1
    if z<0:
        first.setdefault(name,(key,z))

# No endpoint covectors needed: g_r=s H_r(s,k)-H_r(s+1,k) by DU,
# and q_r=sum_{a<r} H_a(s,k-1) by commuting B* past within-width growth.
for s in range(2,S+1):
    for k in range(2,min(s,K)+1):
        w=k-1
        L=F[w][s]-F[w-1][s]
        A=(s+1)*F[w][s]-F[w][s+1]
        V=(s+1)**2*F[w][s]-2*(s+1)*F[w][s+1]+F[w][s+2]-F[w-1][s+1]
        q,Y=A-L,V-2*A+L
        qr=0
        data=[]
        for r in range(1,s+1):
            qr+=H[w][s][r-1]
            if r<k:
                continue
            hr=H[k][s][r]
            gr=s*hr-H[k][s+1][r]
            zr=hr*((s+1)*L-Y)+gr*(L+2*q)-qr*(L+q)
            assert hr>0 and min(gr,qr)>=0
            record("marked group",zr,(s,k,r))
            if data:
                h0,g0,q0,z0=data[-1]
                for name,z in (("g_r/H_r decreases",g0*hr-gr*h0),
                               ("q_r/H_r increases",qr*h0-q0*hr),
                               ("z_r/H_r decreases",z0*hr-zr*h0)):
                    record(name,z,(s,k,r-1))
            data.append((hr,gr,qr,zr))
        assert sum(x[2] for x in data)==q
        hk=F[k][s]-F[k-1][s]
        hk1=F[k][s+1]-F[k-1][s+1]
        hk2=F[k][s+2]-F[k-1][s+2]
        L1=F[w][s+1]-F[w-1][s+1]
        g=sum(x[1] for x in data)
        Aup=(s+1)*F[k][s]-F[k][s+1]
        Vup=(s+1)**2*F[k][s]-2*(s+1)*F[k][s+1]+F[k][s+2]-F[k-1][s+1]
        var=hk*(Vup-2*Aup+hk)-g*g
        assert var>=0 and var+sum(x[3] for x in data)==hk*(hk2-L1)-hk1*(hk1-L)
        if (s,k) in ((5,3),(7,3),(105,16),(120,18)):
            print("s,k",s,k,"earliest/latest floor(1000*z_r/(H_r*L))",
                  [1000*x[3]//(x[0]*L) for x in (data[0],data[-1])])
print("All 2<=k<=min(s,%d), s<=%d; (negative,zero,positive)"%(K,S))
for name,c in stats.items():
    print(name,tuple(c[i] for i in (-1,0,1)),"first negative",first.get(name))
```
