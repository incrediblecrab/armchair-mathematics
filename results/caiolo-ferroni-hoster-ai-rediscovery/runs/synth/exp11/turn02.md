```python
from math import comb, prod, gcd
from functools import reduce
from itertools import product
from time import monotonic

clock = monotonic()

def packed_sum(coeff, W):
    v = 0
    for c in reversed(coeff):
        v = (v << W) + c
    return v

class Split:
    # u,v count omitted coordinate hyperplanes in the clique and independent set.
    # Work in the binomial basis of u,v. A flag cannot witness invalid isolated
    # zero vertices at two adjacent vertices, since its zero sets are nested.
    def __init__(self, a, b, g):
        assert a >= 1 and g >= 2
        self.a, self.b, self.g = a, b, g
        n = a+b
        atoms = n + g*(comb(a,2)+a*b)
        self.size = (n*(atoms.bit_length()+4)+48+7)//8
        self.W = 8*self.size
        self.half = 1 << (self.W-1)
        self.bias = [packed_sum([self.half]*(i+1),self.W) for i in range(n+1)]
        def rows(z):
            C = [[1]]
            for i in range(1,a+1):
                prev = C[-1]+[0]
                C.append([(z+g*k)*prev[k]+(prev[k-1] if k else 0)
                          for k in range(i+1)])
            return C
        self.C0, self.C1 = rows(0), rows(1)
        self.bin = [[comb(i,j) for j in range(i+1)] for i in range(b+1)]
        self.D = {}
        for z in (0,1):
            self.D[z] = [[[(l,self.bin[B][l]*(z+g*k)**(B-l)) for l in range(B)
                           if z+g*k] for B in range(b+1)] for k in range(a+1)]

        full, _ = self.sector(a,b,0,self.C1,1,None,False)
        self.full = full[a][b]
        Z = [self.transport(a,b,self.C0,1,full)]
        cf = self.transport(a-1,b,self.C0,0,full)
        cjet,_ = self.sector(a-1,b,1,self.C0,0,
                             [[-v for v in row] for row in cf],False)
        self.cjet = cjet[a-1][b]
        self.ijet = [self.full]
        for j in range(1,b+1):
            # j special independent vertices: t survive as unmarked singleton
            # blocks; the other j-t are isolated, forbidden zero vertices in IE.
            weights = [(-1)**(j-t)*self.bin[j][t] for t in range(j)]
            B = b-j
            force = [[sum(w*T[k][l] for w,T in zip(weights,Z))
                      for l in range(B+1)] for k in range(a+1)]
            vals, zeta = self.sector(a,B,j,self.C0,1,force,True)
            self.ijet.append(vals[a][B])
            Z.append(zeta)
            del vals, force

    def unpack(self,v,r):
        q = (v+self.bias[r]).to_bytes((r+1)*self.size,'little')
        return [int.from_bytes(q[i:i+self.size],'little')-self.half
                for i in range(0,len(q),self.size)]

    def reflect(self,A,r):
        if r == 0:
            return 1
        z = self.unpack(A,r)
        c, h = 0, []
        for i in range((r+1)//2):
            c += z[r-i]-z[i]
            h.append(c)
        return packed_sum(h+(h[-2::-1] if r%2 else h[::-1]),self.W)

    def transport(self,a,b,C,z,V):
        wide = [[V[k][B]+sum(w*V[k][l] for l,w in self.D[z][k][B])
                 for B in range(b+1)] for k in range(a+1)]
        return [[sum(w*wide[k][B] for k,w in enumerate(C[i]) if w)
                 for B in range(b+1)] for i in range(a+1)]

    def sector(self,a,b,extra,C,z,force,keep):
        vals, wide, zz = [], [], []
        for i in range(a+1):
            row, dw, zw = [], [], []
            sources = [(wide[k],w) for k,w in enumerate(C[i][:-1]) if w]
            for B in range(b+1):
                within = sum(w*row[l] for l,w in self.D[z][i][B])
                A = within + sum(w*v[B] for v,w in sources)
                h = self.reflect(A+(force[i][B] if force else 0),i+B+extra)
                row.append(h)
                dw.append(h+within)
                if keep:
                    zw.append(h+A)
            vals.append(row)
            wide.append(dw)
            if keep:
                zz.append(zw)
        return vals,zz

    def H(self,u,v):
        a,b,g = self.a,self.b,self.g
        P = u*self.cjet + sum(w*h for w,h in zip(self.bin[v],self.ijet))
        h = self.unpack((-1)**(a+b)*P,a+b-1)
        assert h == h[::-1] and min(h)>0
        # Independently count complement colors according to which coordinates
        # vanish, then take the signed constant term of the characteristic polynomial.
        mu = prod(1+g*i for i in range(a))*(1+g*a)**(b-v)*(g*a)**v
        mu -= u*prod(1+g*i for i in range(a-1))*(1+g*(a-1))**b
        assert h[0] == mu
        return h

def direct(a,b,u,v):
    # Independent reference: intersections as point sets over F_5 for gains +/-1.
    n = a+b
    points = list(product(range(5),repeat=n))
    masks = []
    def mask(pred):
        return sum(1<<j for j,x in enumerate(points) if pred(x))
    for i in range(n):
        if (i<a and i>=u) or (i>=a and i-a>=v):
            masks.append(mask(lambda x:x[i]==0))
        for j in range(i):
            if j<a:
                for s in (-1,1):
                    masks.append(mask(lambda x:(x[i]-s*x[j])%5==0))
    flats = {(1<<len(points))-1}
    for m in masks:
        flats.update([t&m for t in flats])
    F = sorted(flats,key=int.bit_count,reverse=True)
    ranks = [{5**i:n-i for i in range(n+1)}[t.bit_count()] for t in F]
    mu, polys = [], []
    for j,t in enumerate(F):
        below = [i for i in range(j) if F[i]&t==t]
        col = {i:-sum(mu[k].get(i,0) for k in below) for i in below}
        col[j]=1
        mu.append(col)
        r = ranks[j]
        h = [abs(col[0])] + [0]*max(0,r-1)
        for i in below:
            for d in range(1,r-ranks[i]):
                for e,c in enumerate(polys[i]):
                    h[d+e] += c*abs(col[i])
        polys.append(h)
    return polys[-1]

def brackets(h):
    d = len(h)-1
    if d%2:
        Q = [h[0]]
        for x in h[1:-1]:
            Q.append(x-Q[-1])
        assert Q[-1]==h[-1]
    else:
        Q=h
    want = d//2
    for bits in (4,7):
        den = 1<<bits
        count, prev, first, last = 0, None, None, None
        for j in range(180):
            sh = j+bits+1
            for m in range(2*den,den,-1):
                val, shift = Q[-1], 0
                for c in reversed(Q[:-1]):
                    shift+=sh
                    val = -m*val + (c<<shift)
                pt = (m,sh)
                if not val:
                    # Do not count the endpoint -1 among roots in (-1,0).
                    if j or m!=2*den:
                        count+=1
                        first=first or (pt,pt)
                        last=(pt,pt)
                    prev=None
                else:
                    if prev and prev[0]!=(val>0):
                        count+=1
                        first=first or (prev[1],pt)
                        last=(prev[1],pt)
                    prev=(val>0,pt)
                if count==want:
                    return count,first,last
            if (Q[0]<<j)>sum(abs(c) for c in Q[1:]):
                break
    return count,first,last

def sturm_gamma(h):
    d=len(h)-1
    G=[]
    for k in range(d//2+1):
        G.append(h[k]-sum(c*comb(d-2*i,k-i) for i,c in enumerate(G)))
    def prim(p):
        while p and not p[-1]:
            p.pop()
        g=reduce(gcd,p,0)
        return [x//g for x in p]
    seq=[prim(G[:]),prim([i*G[i] for i in range(1,len(G))])]
    while seq[-1]:
        a,b=seq[-2][:],seq[-1]
        if b[-1]<0:
            b=[-x for x in b]
        while len(a)>=len(b):
            shift=len(a)-len(b)
            c=a[-1]
            a=[v*b[-1] for v in a]
            for i,x in enumerate(b):
                a[shift+i]-=c*x
            a=prim(a)
        seq.append([-x for x in a])
    seq.pop()
    def V(s):
        s=[x>0 for x in s if x]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return G,(len(seq[0])-len(seq[-1]),
              V([p[-1]*(-1)**(len(p)-1) for p in seq]), V([p[0] for p in seq]))

def main():
    for a,b in [(1,3),(2,2),(3,1)]:
        E=Split(a,b,2)
        for u in range(a+1):
            for v in range(b+1):
                h=E.H(u,v)
                ref=direct(a,b,u,v)
                assert h==ref,(a,b,u,v,h,ref)
        print("explicit F5 lattices matched",a,b,"no marks H",E.H(a,b),flush=True)
    for g in (2,8,64,3,256,16):
        for a,b in ((3,71),(36,38),(72,2)):
            if monotonic()-clock>235:
                return
            E=Split(a,b,g)
            seen=0
            ends=[]
            for u in sorted({0,1,a//2,a}):
                for v in sorted({0,1,b//2,b}):
                    h=E.H(u,v)
                    count,f,l=brackets(h)
                    if count != (len(h)-1)//2:
                        G,(sd,vm,vz)=sturm_gamma(h)
                        print("Sturm",a,b,g,u,v,sd,vm,vz,flush=True)
                        if vm-vz != sd:
                            print("CANDIDATE H ascending",h,"gamma",G,flush=True)
                            return
                    if (u,v) in ((0,0),(a,b)):
                        ends.append((u,v,f,l))
                    seen+=1
            print("split(a,b,g)",(a,b,g),"certified",seen,
                  "end brackets (m,k = -m/2^k)",ends,
                  "seconds",round(monotonic()-clock,1),flush=True)
main()
```
