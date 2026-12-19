```python
from random import Random
from time import monotonic

class Field:
    def __init__(self, q):
        self.q = q
        self.p = 2 if q == 8 else 3
        self.E = list(range(8)) if q == 8 else [a+16*b for b in range(3) for a in range(3)]
        self.nz = self.E[1:]
        self.code = {v:i for i,v in enumerate(self.E)}
        self.ones = int.from_bytes(b'\x11'*512, 'little')
        def mul(x,y):
            if q == 9:
                a,b,c,d = x%16,x//16,y%16,y//16
                return (a*c-b*d)%3 + 16*((a*d+b*c)%3)
            z = 0
            while y:
                if y&1:
                    z ^= x
                y >>= 1
                x <<= 1
                if x&8:
                    x ^= 11
            return z
        self.mt = {x:bytes(mul(x,y) if y in self.code else 0 for y in range(256))
                   for x in self.E}
        self.inv = {x:next(y for y in self.nz if self.mt[x][y]==1) for x in self.nz}
        self.neg = {x:next(y for y in self.E if self.add(x,y)==0) for x in self.E}
        self.root = {self.fpow(x,self.p):x for x in self.E}

    def fpow(self,x,n):
        z = 1
        for _ in range(n):
            z = self.mt[x][z]
        return z

    def add(self,x,y):
        if self.q==8:
            return x^y
        s = x+y
        return s-3*(((s+self.ones)>>2)&self.ones)

    @staticmethod
    def deg(x):
        return (x.bit_length()-1)//8

    @staticmethod
    def coeff(x,i):
        return (x>>(8*i))&255

    def scale(self,x,a):
        if not x or not a:
            return 0
        if a==1:
            return x
        buf = x.to_bytes(self.deg(x)+1,'little')
        return int.from_bytes(buf.translate(self.mt[a]),'little')

    def monic(self,x):
        return self.scale(x,self.inv[self.coeff(x,self.deg(x))])

    def mul(self,x,y):
        z = 0
        while y:
            z = self.add(z,self.scale(x,y&255))
            x <<= 8
            y >>= 8
        return z

    def div(self,x,y):
        d = self.deg(y)
        inv = self.inv[self.coeff(y,d)]
        sub = {c:self.scale(y,self.neg[self.mt[c][inv]]) for c in self.nz}
        quo = 0
        while (e:=self.deg(x)) >= d:
            c = self.coeff(x,e)
            quo |= self.mt[c][inv] << (8*(e-d))
            x = self.add(x,sub[c] << (8*(e-d)))
        return quo,x

    def gcd(self,x,y):
        while y:
            x,y = y,self.div(x,y)[1]
        return self.monic(x)

    def factors(self,F):
        F = self.monic(F)
        d = self.deg(F)
        sub = {a:self.scale(F,self.neg[a]) for a in self.nz}
        # Kernel of v -> v^q-v in F_q[Y]/F. Each vector is packed one byte per coefficient.
        powers, piv, kernel = 1,{},[]
        for j in range(d):
            src = 1<<(8*j)
            img = self.add(powers,self.neg[1]<<(8*j))
            while img:
                e = self.deg(img)
                c = self.coeff(img,e)
                if e not in piv:
                    t = self.inv[c]
                    piv[e] = self.scale(img,t),self.scale(src,t)
                    break
                a,b = piv[e]
                img = self.add(img,self.scale(a,self.neg[c]))
                src = self.add(src,self.scale(b,self.neg[c]))
            else:
                kernel.append(src)
            powers <<= 8*self.q
            while (e:=self.deg(powers)) >= d:
                powers = self.add(powers,sub[self.coeff(powers,e)] << (8*(e-d)))

        # The kernel separates the distinct primary factors, including for non-squarefree F.
        parts = [F]
        for v in kernel[1:]:
            chunks = []
            for part in parts:
                rem = self.div(v,part)[1] if self.deg(v)>=self.deg(part) else v
                if self.deg(rem)>0:
                    for s in self.E[:-1]:
                        t = self.gcd(part,self.add(rem,self.neg[s]))
                        if t!=1:
                            if t==part:
                                break
                            part,r = self.div(part,t)
                            assert r==0
                            chunks.append(t)
                chunks.append(part)
            parts = chunks
            if len(parts)==len(kernel):
                break
        assert len(parts)==len(kernel)
        fac = []
        for v in parts:
            e = 1
            while True:
                L = self.deg(v)
                der = sum(self.mt[i%self.p][self.coeff(v,i)] << (8*(i-1))
                          for i in range(1,L+1))
                if der:
                    s,r = self.div(v,self.gcd(v,der))
                    assert r==0 and L%self.deg(s)==0
                    fac.append((s,e*(L//self.deg(s))))
                    break
                v = sum(self.root[self.coeff(v,i)] << (8*(i//self.p))
                        for i in range(0,L+1,self.p))
                e *= self.p
        check = 1
        for s,e in fac:
            for _ in range(e):
                check = self.mul(check,s)
        assert check==F
        return fac

    def divisors(self,F,m):
        groups = self.factors(F)
        choices = [(1,0)]
        remaining = self.deg(F)
        for s,e in groups:
            d = self.deg(s)
            remaining -= d*e
            more = []
            for v,j in choices:
                for t in range(min(e,(m-j)//d)+1):
                    if j+t*d+remaining>=m:
                        more.append((v,j+t*d))
                    if t<e:
                        v = self.mul(v,s)
            choices = more
        return [v for v,j in choices if j==m]

def peel(K,n,A,B,C,D):
    # B,C denote B/X,C/X here.
    word = []
    for j in range(n,0,-1):
        m = j//2
        if j%2:
            x,y = K.coeff(B,m),K.coeff(A,m)
        else:
            x,y = K.coeff(A,m),K.coeff(B,m-1)
        if not x or not y:
            return
        u = K.mt[x][K.inv[y]]
        v = K.neg[u]
        word.append(u)
        if j%2:
            B,D = K.add(B,K.scale(A,v)),K.add(D,K.scale(C,v)<<8)
        else:
            A,C = K.add(A,K.scale(B,v)<<8),K.add(C,K.scale(D,v))
    if (A,B,C,D)==(1,0,0,1):
        return word[::-1]

def replay(K,w,k):
    l,r = [0]*(k+1),[0]*(k+1)
    vertices = []
    for j,u in enumerate(w):
        assert u
        x,y = (l,r) if j%2==0 else (r,l)
        vertices.append(tuple(x))
        x[0] = K.add(x[0],u)
        for i in range(2,k+1):
            t = K.mt[r[0]][l[i-2]] if i%4>=2 else K.mt[l[0]][r[i-2]]
            x[i] = K.add(t,K.neg[y[i]])
            if j%2==0 and i==2:
                x[1] = x[2]
    assert not any(l) and not any(r)
    for j,v in enumerate(vertices):
        t = vertices[(j+1)%len(w)]
        a,b = (v,t) if j%2==0 else (t,v)
        assert a[1]==a[2] and b[1]==0
        assert all(K.add(a[i],b[i])==(K.mt[b[0]][a[i-2]] if i%4>=2 else K.mt[a[0]][b[i-2]])
                   for i in range(2,k+1))
    count = len(set(vertices[::2])) + len(set(vertices[1::2]))
    assert count==len(w)
    return count

def search(K,n,seconds):
    m = n//2
    rng = Random(102**4*K.q+n)
    start = monotonic()
    trials = splits = 0
    while monotonic()-start < seconds:
        trials += 1
        if n%2:
            C = (1<<(8*(m-1))) + sum(rng.choice(K.E)<<(8*i) for i in range(m-1))
            h = rng.choice(K.nz)
            B = K.add(h<<(8*m),K.scale(C,K.neg[h]))
            F = K.add(1,K.mul(B,C)<<8)
            def matrix(s):
                A = K.scale(s,K.inv[s&255])
                D,r = K.div(F,A)
                assert r==0 and (D&255)==1
                return A,B,C,D
            degree = m
        else:
            D = (rng.choice(K.nz)<<(8*(m-1))) + 1
            D += sum(rng.choice(K.E)<<(8*i) for i in range(1,m-1))
            A = D | (rng.choice(K.nz)<<(8*m))
            G = K.add(K.mul(A,D),K.neg[1])
            assert (G&255)==0
            F = G>>8
            def matrix(s):
                C,r = K.div(F,s)
                assert r==0
                return A,s,C,D
            degree = m-1
        for s in K.divisors(F,degree):
            splits += 1
            W = matrix(s)
            w = peel(K,n,*W)
            if w is None:
                continue
            if n%2:
                tail = [K.mt[u][K.inv[h] if i%2==0 else h] for i,u in enumerate(w)]
            else:
                tail = [K.neg[u] for u in w]
            counts = [replay(K,w+tail,k) for k in (2*n-4,2*n-5)]
            print("hit q,n",K.q,n,"trials,splits",trials,splits,"h",K.code[h] if n%2 else "-",
                  "w","".join(str(K.code[u]) for u in w),"replays",counts,flush=True)
            return
    print("partial q,n",K.q,n,"trials,splits",trials,splits,flush=True)

fields = {q:Field(q) for q in (8,9)}
cases = [(8,13),(9,13),(8,15),(9,17),(9,20),
         (8,19),(9,19),(8,21),(8,23),(9,23),(8,25),(9,25),
         (8,27),(8,29),(9,29),(8,31),(9,31),(9,32)]
for q,n in cases:
    search(fields[q],n,12)
```
