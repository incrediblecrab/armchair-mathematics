```python
from math import comb, factorial, floor, log, pi, tan
from time import monotonic
from ctypes import (CDLL, Structure, POINTER, byref, c_int, c_size_t,
                    c_void_p, c_char_p, create_string_buffer)
from ctypes.util import find_library

class Z(Structure):
    _fields_ = [('alloc', c_int), ('size', c_int), ('data', c_void_p)]

libname = find_library('gmp')
if libname:
    lib = CDLL(libname)
    PZ = POINTER(Z)
    def bind(name, args, restype=None):
        fn = getattr(lib, '__gmpz_' + name)
        fn.argtypes, fn.restype = args, restype
        return fn
    init = bind('init', [PZ])
    clear = bind('clear', [PZ])
    load = bind('import', [PZ,c_size_t,c_int,c_size_t,c_int,c_size_t,c_char_p])
    store = bind('export', [c_void_p,POINTER(c_size_t),c_int,c_size_t,c_int,c_size_t,PZ], c_void_p)
    mul = bind('mul', [PZ,PZ,PZ])
    plus = bind('addmul', [PZ,PZ,PZ])
    minus = bind('submul', [PZ,PZ,PZ])

def nextrow(k, p, prev, c):
    # Derivatives at z=0 of exp(c*x*z) times the Eulerian EGF.
    u = p+[0]
    v = [0]+p
    w = [0]+prev+[0]
    return [(j+1)*u[j]+(k+c+1-j)*v[j]-k*c*w[j] for j in range(k+2)]

def uniform_band(c,t,deg,A,F):
    # x^c H*(U_(t-c,t)) = (-1)^(c+1) times
    # -[c+1]_x A_t + sum_j (-1)^j binom(t,j) x^j [c-j]_x F_(t-j).
    # F_k = binomial Eulerian, [i]_x = 1+...+x^(i-1).
    if deg < 0:
        return []
    N = c+deg+1
    diff = [0]*(N+c+2)
    def box(p,off,width,wt):
        for i,v in enumerate(p[:N-off]):
            w = wt*v
            diff[i+off] += w
            diff[i+off+width] -= w
    box(A,0,c+1,-1)
    for j in range(c):
        box(F[j],j,c-j,(-1)**j*comb(t,j))
    acc = sum(diff[:c])
    out = []
    for v in diff[c:N]:
        acc += v
        out.append((-1)**(c+1)*acc)
    return out

def endpoints(q):
    m = q*q+1
    n = 2*m
    r = n-4
    W = 8*((factorial(n).bit_length()+2*n+127)//64)
    def packed(p):
        return b''.join(v.to_bytes(W,'little') for v in p)

    # Invert the triangular cardinality convolution of Q on spanning
    # complements; its inverse has binomial-Eulerian entries F_(n-t).
    # For u_t nonspanning t-subsets (t>=4), the correction to uniform is
    # sum_t u_t (F_(n-t)*Y_t - A_(n-t)*T_t), where
    # T_t=H*(U_(t-3,t)), Y_t=sum_i binom(t,i)(-x)^(t-i)T_i-(-x)^(t-4).
    # T_i=0 for i<4. In particular T_4=1, Y_4=0: Delta_4=-A_r.
    A = [1]
    F = [[1],[],[],[]]
    for k in range(n):
        A = nextrow(k,A,[],0) if k == 0 else [
            (j+1)*a+(k+1-j)*b for j,(a,b) in enumerate(zip(A+[0],[0]+A))]
        F = [nextrow(k,F[0],F[1],1)]+F[:3]
    H = uniform_band(4,n,n-5,A,F)
    raw = packed(H)
    cap = len(raw)
    if libname:
        regs = [Z() for _ in range(5)]
        for z in regs:
            init(byref(z))
        total,p1,p2,prod,wt = map(byref,regs)
        def put(dst,b):
            load(dst,len(b),-1,1,0,0,b)
        put(total,raw)
    else:
        total = int.from_bytes(raw,'little')

    ah = [[1],[],[]]
    fh = [[1],[],[]]
    dh = [[1],[]]
    for t in range(m+1):
        k = n-t
        if t==4:
            slope = A[:r]  # ordinary Eulerian A_r
        if t>=4:
            T = uniform_band(3,t,t-4,ah[0],fh)
            # Replace F's by A's and A_t by (exp(-xz)A(z))^(t)(0).
            # The two extra monomials have degrees above t-5 after division.
            Y = uniform_band(3,t,t-5,dh[0],ah)
            assert T == T[::-1] and Y == Y[::-1]
            u = comb(m,t)+q*m*comb(q+1,t)
            if libname:
                put(wt,u.to_bytes((u.bit_length()+7)//8,'little'))
            for left,right,sg in ((F[0],Y,1),(A,T,-1)):
                if not right:
                    continue
                a,b = packed(left),packed(right)
                if libname:
                    put(p1,a); put(p2,b)
                    mul(prod,p1,p2)
                    (plus if sg==1 else minus)(total,prod,wt)
                else:
                    total += sg*u*int.from_bytes(a,'little')*int.from_bytes(b,'little')
        if t == m:
            break
        # Run the large-index Eulerian rows backward so storage is linear
        # in the number of coefficients, rather than a table of tall rows.
        old = []
        last = 0
        for j in range(k):
            last = (A[j]-(k-j)*last)//(j+1)
            old.append(last)
        A = old
        ff,fp = F[:2]
        fpp = [((i+2)*fp[i+1]+(k-i)*fp[i]-ff[i+1])//(k-1)
               for i in range(k-1)]
        F = [fp,fpp]
        p = ah[0]
        ah = [[(j+1)*a+(t+1-j)*b for j,(a,b) in enumerate(zip(p+[0],[0]+p))]]+ah[:2]
        fh = [nextrow(t,fh[0],fh[1],1)]+fh[:2]
        dh = [nextrow(t,dh[0],dh[1],-1),dh[0]]
    if libname:
        assert 0 < regs[0].size*8 <= cap
        buf = create_string_buffer(cap)
        store(buf,None,-1,1,0,0,total)
        raw = buf.raw
        for z in regs:
            clear(byref(z))
    else:
        raw = total.to_bytes(cap,'little')
    H = [int.from_bytes(raw[i:i+W],'little') for i in range(0,cap,W)]
    R = [a-((m-1)*m*m//4)*b for a,b in zip(H,slope)]
    assert H==H[::-1] and R==R[::-1] and min(R)>0
    assert H[0]==comb(n-1,4)-comb(m,4)-q*m*comb(q+1,4)
    return H,R

def sign_at(p,a,b):
    # Integer ball Horner: each rounding error is <1 and |x|<=1.
    v = p[-1]<<12
    for c in reversed(p[:-1]):
        v = (c<<12)-((a*v)>>b)
    if abs(v)>len(p):
        return 1 if v>0 else -1
    v = p[-1]
    for i,c in enumerate(reversed(p[:-1]),1):
        v = (c<<(i*b))-a*v
    return (v>0)-(v<0)

def normalize(a,b):
    h = min(b,(a&-a).bit_length()-1)
    return a>>h,b-h

def certificate(P,R):
    r = len(P)
    d = (r-2)//2
    for scale in (2,4,8):
        cuts = [(0,0)]
        want = -1
        for i in range(1,r*scale//2+1):
            if 2*i==r*scale:
                a,b = (1<<32)-1,32
            else:
                logu = -pi/tan(pi*i/(r*scale))/log(2)
                e = floor(logu)
                a,b = normalize(round(2**(logu-e+20)),20-e)
            if sign_at(P,a,b)==want and sign_at(R,a,b)==want:
                cuts.append((a,b))
                want = -want
        if len(cuts)==d+1:
            break
    else:
        return len(cuts)-1,None
    orientations = []
    for i,(l,h) in enumerate(zip(cuts,cuts[1:])):
        st = (-1)**i
        for _ in range(90):
            b = max(l[1],h[1])
            v = normalize((l[0]<<(b-l[1]))+(h[0]<<(b-h[1])),b+1)
            f,g = st*sign_at(P,*v),st*sign_at(R,*v)
            if f!=g:
                orientations.append((g>f)-(g<f))
                break
            if f==0:
                orientations.append(0)
                break
            if f>0: l=v
            else: h=v
        else:
            orientations.append(0)
    return d,tuple(orientations.count(i) for i in (-1,0,1))

start = monotonic()
lasttime,lastn = 0,1
for q in ((5,23,25,27) if libname else (5,11)):
    n = 2*(q*q+1)
    if q!=23 and monotonic()-start+lasttime*(n/lastn)**4.5>265:
        break
    t0 = monotonic()
    P,R = endpoints(q)
    d = (n-6)//2
    def top(p):
        return (-1)**d*sum(i*a*(-1)**(i-1) for i,a in enumerate(p) if i)
    L,L1 = top(P),top(R)
    if q==5:
        assert L==6730496933636849305763476512854963272554833007692966522228
        assert L1==6328763728296975501243291635136296860904132081160199597428
    print("q,rank,endpoint constants,floor(j_leading_zero),polynomial seconds:",
          q,n-4,(P[0],R[0]),(q*q)*L//(L-L1),round(monotonic()-t0,2),flush=True)
    brackets,order = certificate(P,R)
    print("degree,common negative reciprocal-pair brackets,orientation (-,tie/unresolved,+):",
          d,brackets,order,"total seconds:",round(monotonic()-t0,2),flush=True)
    if brackets!=d:
        break
    lasttime,lastn = monotonic()-t0,n
```
