```python
from pathlib import Path
import sys, time, pickle, ctypes, shutil, subprocess
from collections import Counter

work = Path("/tmp/schett-root-parity-uy4ewz6f")
sys.path.insert(0, str(work))
import engine as e

cpp = r'''
#include <gmpxx.h>
#include <vector>
#include <sstream>
#include <cstdlib>
using Z=mpz_class;
using P=std::vector<Z>;
P readp(const char *s){
    std::istringstream in(s);
    P p; Z z;
    while(in >> z) p.push_back(z);
    while(!p.empty() && p.back()==0) p.pop_back();
    Z g=0;
    for(const Z &v:p) mpz_gcd(g.get_mpz_t(),g.get_mpz_t(),v.get_mpz_t());
    if(g>1) for(Z &v:p) mpz_divexact(v.get_mpz_t(),v.get_mpz_t(),g.get_mpz_t());
    return p;
}
Z power(const Z &z,unsigned k){
    Z v; mpz_pow_ui(v.get_mpz_t(),z.get_mpz_t(),k); return v;
}
extern "C" int chain(const char *as,const char *bs,int *out){
    P a=readp(as),b=readp(bs);
    if(a.empty() || a.size()<b.size()) return -1;
    int last[3]={},var[3]={};
    auto record=[&](const P &f){
        int l=sgn(f.back());
        int s[3]={((f.size()-1)%2 ? -l:l),sgn(f.front()),l};
        for(int i=0;i<3;i++) if(s[i]){
            if(last[i] && last[i]!=s[i]) var[i]++;
            last[i]=s[i];
        }
    };
    record(a);
    Z oldlc=1,psi=1;
    bool first=true;
    while(!b.empty()){
        record(b);
        if(b.size()==1){ a.swap(b); break; }
        unsigned delta=a.size()-b.size();
        Z lc=abs(b.back());
        Z divisor= first ? Z(1) : oldlc*power(psi,delta);
        int orient=sgn(b.back());
        for(int k=delta;k>=0;k--){
            Z q=a[k+b.size()-1];
            if(orient<0) q=-q;
            for(int j=0;j<k+(int)b.size()-1;j++){
                a[j]*=lc;
                if(j>=k) mpz_submul(a[j].get_mpz_t(),q.get_mpz_t(),b[j-k].get_mpz_t());
            }
            a.pop_back();
        }
        while(!a.empty() && a.back()==0) a.pop_back();
        for(Z &v:a){
            if(!mpz_divisible_p(v.get_mpz_t(),divisor.get_mpz_t())) return -2;
            mpz_divexact(v.get_mpz_t(),v.get_mpz_t(),divisor.get_mpz_t());
            v=-v;
        }
        if(delta==1) psi=lc;
        else if(delta>1){
            Z v=power(lc,delta),w=power(psi,delta-1);
            if(!mpz_divisible_p(v.get_mpz_t(),w.get_mpz_t())) return -3;
            mpz_divexact(psi.get_mpz_t(),v.get_mpz_t(),w.get_mpz_t());
        }
        oldlc=lc; first=false; a.swap(b);
    }
    out[0]=a.size()-1;
    for(int i=0;i<3;i++) out[i+1]=var[i];
    return 0;
}
'''
(work/"prs.cpp").write_text(cpp)
cc = shutil.which("g++") or shutil.which("c++")
native = False
if cc:
    p = subprocess.run([cc,"-O2","-std=c++17","-shared","-fPIC",str(work/"prs.cpp"),
                        "-lgmpxx","-lgmp","-o",str(work/"prs.so")],capture_output=True,text=True)
    native = p.returncode==0
    if not native:
        print("compiler diagnostic:",p.stderr[:1200])
print("native signed subresultant PRS:",native,flush=True)

driver = r'''
from pathlib import Path
import ctypes, pickle
from collections import Counter
import engine as e

work = Path(__file__).parent
try:
    lib = ctypes.CDLL(str(work/"prs.so"))
except OSError:
    lib = None
if lib:
    lib.chain.argtypes = [ctypes.c_char_p,ctypes.c_char_p,ctypes.POINTER(ctypes.c_int)]
    lib.chain.restype = ctypes.c_int

def chain(a,b):
    if lib:
        s = lambda f: " ".join(map(str,f)).encode()
        out = (ctypes.c_int*4)()
        rc = lib.chain(s(a),s(b),out)
        if rc: raise ArithmeticError(("subresultant scaling",rc,a,b))
        return tuple(out)
    a,b = e.primitive(a[:]),e.primitive(b[:])
    ps = [a]
    while b:
        ps.append(b)
        a,b = b,e.signed_rem(a,b)
    return (len(a)-1,e.variations([p[-1]*(-1)**(len(p)-1) for p in ps]),
            e.variations([p[0] for p in ps]),e.variations([p[-1] for p in ps]))

def sfcount(g):
    if len(g)==1: return 0,True
    gd,vm,v0,vp = chain(g,[j*g[j] for j in range(1,len(g))])
    if not gd: return vm-v0,True
    from sympy import Poly, symbols, ZZ
    x = symbols("x")
    factors = Poly.from_list(g[::-1],x,domain=ZZ).sqf_list()[1]
    n = 0
    for f,k in factors:
        a = list(map(int,f.all_coeffs()[::-1]))
        gd,vm,v0,vp = chain(a,[j*a[j] for j in range(1,len(a))])
        assert gd==0
        n += k*(vm-v0)
    return n,False

def summed(rec):
    w,i,S,E = rec
    assert S==S[::-1]
    g = e.primitive(e.gamma(S))
    if not g: return {"zero":1}
    formal = len(S)-1
    minusone = formal-2*(len(g)-1)
    zero = 0
    while not g[0]:
        zero += 1
        g.pop(0)
    assert min(g)>=0 and minusone>=0
    n,simple = sfcount(g)
    neg = 2*n+minusone
    deg = max(k for k,v in enumerate(S) if v)
    if neg+zero!=deg:
        print("SUM DEFICIT",w,i,S,"gamma",g,"t=0,-1 multiplicities",zero,minusone,
              "negative gamma roots counted with multiplicity",n,flush=True)
        raise ArithmeticError("candidate")
    return {"slices":1,"degree":deg,"gamma_negative":n,"negative":neg,
            "at_zero":zero,"at_minus_one":minusone,
            "simple_slices":int(simple and zero<=1 and minusone<=1)}

def branch(rec):
    w,i,S,E = rec
    O = [s-a for s,a in zip(S,E)]
    a,b = E[:],O[:]
    while a and not a[-1]: a.pop()
    while b and not b[-1]: b.pop()
    if not a or not b: return {"zero_branch":1},None
    if len(a)<len(b): a,b=b,a
    gd,vm,v0,vp = chain(a,b)
    good = len(a)-len(b)<=1 and abs(vm-vp)==len(a)-1-gd
    data = {"pairs":1, "weak_interlace":int(good),"strict_interlace":int(good and not gd),
            "common_degree":gd,"failed":int(not good)}
    return data,(None if good else (w,i,E,O,gd,vm,vp))

def runbatch(path,kind):
    rows = pickle.loads(path.read_bytes())
    totals = Counter()
    witness = None
    for rec in rows:
        if kind=="sum": totals.update(summed(rec))
        else:
            data,ex = branch(rec)
            totals.update(data)
            if witness is None and ex is not None: witness=ex
    result = (totals,witness)
    (work/(path.stem+"."+kind)).write_bytes(pickle.dumps(result))
    return result
'''
(work/"checks.py").write_text(driver)
import checks as c
# Check the native PRS against a differently normalized integer Sturm chain,
# including abnormal degree drops, common factors, and negative leading terms.
import random
rng = random.Random(117)
for _ in range(110):
    d = rng.randrange(3,14)
    a = [rng.randrange(-8,9) for j in range(d)]+[rng.choice([-3,1,5])]
    b = [rng.randrange(-6,7) for j in range(rng.randrange(d))]+[rng.choice([-2,1,4])]
    if _%3==0:
        a = [0]+a
        b = [0]+b
    actual = c.chain(a,b)
    ps = [a,b]
    while True:
        t = e.signed_rem(ps[-2],ps[-1])
        if not t: break
        ps.append(t)
    expected = (len(ps[-1])-1,e.variations([p[-1]*(-1)**(len(p)-1) for p in ps]),
                e.variations([p[0] for p in ps]),e.variations([p[-1] for p in ps]))
    assert actual==expected,(a,b,actual,expected)
start = time.monotonic()
for kind in ("sum","branch"):
    for family in ("B","A"):
        tally = Counter()
        files = sorted(work.glob(family+"*.pkl"))
        for k,path in enumerate(files):
            out = work/(path.stem+"."+kind)
            data,ex = pickle.loads(out.read_bytes()) if out.exists() else c.runbatch(path,kind)
            tally.update(data)
            if ex is not None and tally["failed"]==data["failed"]:
                print("first split failure",ex,flush=True)
            if k==len(files)-1 or (k+1)%6==0 or time.monotonic()-start>225:
                print(kind,path.stem,dict(tally),"sec",round(time.monotonic()-start,1),flush=True)
            if time.monotonic()-start>225: break
        if time.monotonic()-start>225: break
    if time.monotonic()-start>225: break
```
