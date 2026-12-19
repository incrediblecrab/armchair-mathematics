```python
from pathlib import Path

src = Path("co1_leech_experiment.py").read_text()
src = src.replace("    return reps", """    for p in list(reps.values()):
        q = p
        while q != I:
            reps.setdefault(shape(q),q)
            q = compose(q,p)
    return reps""")
src = src.replace("    hist=Counter()", """    typ = np.zeros(1<<24,dtype=np.uint8)
    for i in range(24):
        n = 1<<i
        cross = sum(1<<j for j in range(i) if qr[j]&n)
        t = np.arange(n,dtype=np.uint32) & cross
        for sh in (16,8,4,2,1): t ^= t>>sh
        typ[n:2*n] = typ[:n] ^ (t&1) ^ q(n)
    typ = np.where(typ,3,4).astype(np.uint8)
    assert np.all(typ[short]==4)
    typ[short]=2; typ[0]=0
    assert np.bincount(typ).tolist()==[1,0,98280,8386560,8292375]
    def fastfix(mat):
        cols=(powers@((mat-e)&1)).tolist()
        P={}; ker=[]
        for i,col in enumerate(cols):
            x=col; y=1<<i
            while x and x.bit_length() in P:
                a,b=P[x.bit_length()]; x^=a; y^=b
            if x: P[x.bit_length()]=(x,y)
            else: ker.append(y)
        vs=np.zeros(1<<len(ker),dtype=np.int32)
        for i,x in enumerate(ker):
            n=1<<i; vs[n:2*n]=vs[:n]^x
        ct=np.bincount(typ[vs],minlength=5)
        return tuple(map(int,ct[2:5]))
    hist=Counter()""")
src = src.replace("f=fixed(eps[:,None]*L[np.argsort(p)])", """S=eps[:,None]*L[np.argsort(p)]
            m=inv@S
            assert np.all(m%8==0)
            f=fastfix(m//8)
            if s==0: assert f==fixed(S)""")
src = src.replace('    print("histogram (a,b,c,H4 count):",[(f,int(v*2048*244823040)) for f,v in sorted(hist.items())])', '''
    print("missing ambient classes by fixed-point incidence, as integer masses:")
    for j in (0,1):
        m=N*(1-sum(v*f[j] for f,v in covered.items()))
        print("type",j+2,"remaining weighted incidence",m,"over",N)
    # Complete the monomial generators by a sextet isometry.
    T=next(it.combinations(A,4))
    t=sum(1<<i for i in T)
    sext=[t]+[t^o for o in octads if (t&o)==t]
    assert len(sext)==6 and sum(sext)==U
    X=2*e.copy()
    for b in sext:
        ix=list(bits(b)); X[np.ix_(ix,ix)]-=1
    X[list(T)]*=-1
    M=inv@X@L
    assert np.all(M%16==0) and np.array_equal(X.T@X,4*e)
    lib=[M//16]
    for p in gens: lib.append((inv@L[np.argsort(p)])//8)
    for b in B:
        signs=np.array([1-2*(b>>i&1) for i in range(24)])
        lib.append(inv@(signs[:,None]*L)//8)
    lib += [lib[rng.randrange(len(lib))]@lib[rng.randrange(len(lib))] for _ in range(48)]
    for m in lib: assert np.array_equal(m.T@Q@m,Q)
    def ordtrace(m):
        u=m; tr=[]
        for i in range(1,151):
            tr.append(int(np.trace(u)))
            if abs(tr[-1])==24: return i,tuple(tr[:8]),tr[-1]//24
            u=u@m
        raise ArithmeticError("order")
    unknown=Counter()
    m=e
    for _ in range(18000):
        m=m@rng.choice(lib)
        f=fastfix(m)
        if not f[2] and (f[0] or f[1]):
            u=m if np.trace(m)>=0 else -m
            unknown[f,ordtrace(u)[0]]+=1
    print("sample only, frame-free (fixed counts, projective order):",sorted(unknown.items()),flush=True)
''')
path=Path("co1_frame_and_sample.py")
if path.exists() and path.read_text()!=src:
    raise RuntimeError("Experiment filename already in use")
if not path.exists():
    path.write_text(src)
exec(compile(src,str(path),"exec"))
```
