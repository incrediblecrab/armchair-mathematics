```python
from math import comb, gcd
from functools import cache
from itertools import permutations
from collections import Counter
import ctypes, tempfile, subprocess, shutil, time
from pathlib import Path

start = time.monotonic()

@cache
def cols(k):
    A = [comb(k-h,h) for h in range(k//2+1)]
    B = [0]+[comb(k-h-1,h-1) for h in range(1,len(A))]
    return A,B,[a+b for a,b in zip(A,B)]

def insert(F,n,r):
    m,e,f = n//2,n%2,(n+r)%2
    m1 = (n+r)//2
    G = [[0]*(m1+1-i) for i in range(m1+1)]
    for i,row in enumerate(F):
        a = 2*i+1-e+r
        _,bx,lx = cols(a)
        for j,v in enumerate(row):
            if not v: continue
            b,c = 2*j+e+r,2*(m-i-j)+e+r
            _,by,ly = cols(b)
            az,_,lz = cols(c)
            for x in range(max(0,r-len(ly)-len(lz)+2),min(r,len(lx)-1)+1):
                dest = G[(a-1+f)//2-x]
                l,q,s = lx[x],bx[x],r-x
                for y in range(max(0,s-len(lz)+1),min(s,len(ly)-1)+1):
                    z = s-y
                    dest[(b-f)//2-y] += v*(l*ly[y]*az[z]-(q*ly[y]+l*by[y])*lz[z])
    return G

@cache
def pref(w):
    return insert(pref(w[:-1]),sum(w[:-1]),w[-1]) if w else [[1]]

def total(w):
    v,n=1,0
    for r in w:
        n+=r
        v*=comb(n+r,r)
    return v//(n+1)

def records(w,F,indices):
    m=len(F)-1
    assert sum(map(sum,F))==total(w)
    O=[0]*(m+1)
    out=[]
    for i,S in enumerate(F):
        assert S==S[::-1]
        for j,v in enumerate(S):
            O[j]+=v-F[m-i-j][j]
            assert 0<=O[j]<=v
        if i in indices:
            out.append((w,i,S,O[:len(S)]))
    return out

assert pref((2,2))==[[1,10,1],[3,3],[0]]
rows={"A":[],"B":[]}
for R in range(4,33):
    ws=[(2*R,)+p+(2*R,) for p in permutations((1,3,4))]
    fs=[pref(w[:-1]) for w in ws]
    bits=max(total(w).bit_length() for w in ws)
    packed=[[sum(f[i][j]<<(bits*k) for k,f in enumerate(fs)) for j in range(len(row))]
            for i,row in enumerate(fs[0])]
    G=insert(packed,2*R+8,2*R)
    for k,w in enumerate(ws):
        F=[[(v>>(bits*k))% (1<<bits) for v in row] for row in G]
        rows["A"]+=records(w,F,range(2*R-1))
    pref.cache_clear()
for a in range(2,25):
    for b in range(2,25):
        w=(2*a,1,2*b+1,2)
        for u in (w,w[::-1]):
            h=sum(u)//4
            rows["B"]+=records(u,insert(pref(u[:-1]),sum(u[:-1]),u[-1]),range(h-1,h+2))
    pref.cache_clear()
print("generated", {k:len(v) for k,v in rows.items()},round(time.monotonic()-start,1),flush=True)

# Fraction-free signed Euclidean PRS. A dyadic-interval filter proves signs
# without carrying the full resultant-sized coefficients. An uncertain sign
# or non-normal degree drop goes to the exact subresultant implementation.
cpp=r'''
#include <gmpxx.h>
#include <vector>
#include <sstream>
#include <algorithm>
using Z=mpz_class;
using P=std::vector<Z>;
P readp(const char *s){
    std::istringstream in(s); P p; Z z;
    while(in>>z) p.push_back(z);
    while(!p.empty() && p.back()==0) p.pop_back();
    Z g=0;
    for(const Z &v:p) mpz_gcd(g.get_mpz_t(),g.get_mpz_t(),v.get_mpz_t());
    if(g>1) for(auto &v:p) mpz_divexact(v.get_mpz_t(),v.get_mpz_t(),g.get_mpz_t());
    return p;
}
struct Interval{Z l,h;};
using V=std::vector<Interval>;
V enc(const P &p){V v; for(auto &x:p)v.push_back({x,x});return v;}
Interval mul(const Interval&a,const Interval&b){
    if(a.l>=0){
        if(b.l>=0)return {a.l*b.l,a.h*b.h};
        if(b.h<=0)return {a.h*b.l,a.l*b.h};
        return {a.h*b.l,a.h*b.h};
    }
    if(a.h<=0){
        if(b.l>=0)return {a.l*b.h,a.h*b.l};
        if(b.h<=0)return {a.h*b.h,a.l*b.l};
        return {a.l*b.h,a.l*b.l};
    }
    if(b.l>=0)return {a.l*b.h,a.h*b.h};
    if(b.h<=0)return {a.h*b.l,a.l*b.l};
    Z u=a.l*b.h,v=a.h*b.l,w=a.l*b.l,z=a.h*b.h;
    return {std::min(u,v),std::max(w,z)};
}
void clip(V &a,int prec){
    int bits=0;
    for(auto &s:a) bits=std::max(bits,(int)std::max(mpz_sizeinbase(s.l.get_mpz_t(),2),mpz_sizeinbase(s.h.get_mpz_t(),2)));
    if(bits>prec) for(auto &s:a){
        mpz_fdiv_q_2exp(s.l.get_mpz_t(),s.l.get_mpz_t(),bits-prec);
        mpz_cdiv_q_2exp(s.h.get_mpz_t(),s.h.get_mpz_t(),bits-prec);
    }
}
struct Tracker{
    int last[2]={},var[2]={};
    void add(int sign,int degree){
        int ss[2]={degree%2 ? -sign:sign,sign};
        for(int i=0;i<2;i++){if(last[i] && last[i]!=ss[i])var[i]++;last[i]=ss[i];}
    }
};
bool filter(const P &p,const P &q,int *out,int prec){
    V a=enc(p),b=enc(q);
    Tracker t;
    t.add(sgn(p.back()),p.size()-1);
    while(!b.empty()){
        int sign=b.back().l>0 ? 1 : (b.back().h<0 ? -1:0);
        if(!sign)return false;
        int n=b.size()-1;
        t.add(sign,n);
        if(!n){out[0]=0;out[1]=t.var[0];out[2]=t.var[1];return true;}
        if(a.size()<b.size())return false;
        Interval lc=b.back();
        if(sign<0)lc={-lc.h,-lc.l};
        for(int k=(int)a.size()-(int)b.size();k>=0;k--){
            Interval top=a.back(); a.pop_back();
            if(sign<0)top={-top.h,-top.l};
            for(int j=0;j<(int)a.size();j++){
                Interval c=mul(lc,a[j]);
                if(j>=k){
                    Interval d=mul(top,b[j-k]);
                    c.l-=d.h;c.h-=d.l;
                }
                a[j]=std::move(c);
            }
            clip(a,prec);
        }
        for(auto &s:a){s.l.swap(s.h);s.l=-s.l;s.h=-s.h;}
        a.swap(b);
    }
    return false;
}
Z pw(const Z&z,unsigned k){Z a;mpz_pow_ui(a.get_mpz_t(),z.get_mpz_t(),k);return a;}
extern "C" int chain(const char*as,const char*bs,int*out){
    P a=readp(as),b=readp(bs);
    if(a.empty()||b.empty()||a.size()<b.size())return -1;
    if(a.size()>=14 && filter(a,b,out,160+10*a.size()))return 1;
    Tracker t; t.add(sgn(a.back()),a.size()-1);
    Z oldlc=1,psi=1;bool first=true;
    while(!b.empty()){
        int sign=sgn(b.back());
        t.add(sign,b.size()-1);
        if(b.size()==1){a.swap(b);break;}
        unsigned delta=a.size()-b.size();
        Z lc=abs(b.back()),div=first?Z(1):oldlc*pw(psi,delta);
        for(int k=delta;k>=0;k--){
            Z q=a.back();a.pop_back();if(sign<0)q=-q;
            for(int j=0;j<(int)a.size();j++){
                a[j]*=lc;
                if(j>=k)mpz_submul(a[j].get_mpz_t(),q.get_mpz_t(),b[j-k].get_mpz_t());
            }
        }
        while(!a.empty()&&a.back()==0)a.pop_back();
        for(auto&v:a){
            if(!mpz_divisible_p(v.get_mpz_t(),div.get_mpz_t()))return -2;
            mpz_divexact(v.get_mpz_t(),v.get_mpz_t(),div.get_mpz_t());v=-v;
        }
        if(delta==1)psi=lc;
        else if(delta>1){
            Z v=pw(lc,delta),w=pw(psi,delta-1);
            if(!mpz_divisible_p(v.get_mpz_t(),w.get_mpz_t()))return -3;
            mpz_divexact(psi.get_mpz_t(),v.get_mpz_t(),w.get_mpz_t());
        }
        oldlc=lc;first=false;a.swap(b);
    }
    out[0]=a.size()-1;out[1]=t.var[0];out[2]=t.var[1];return 0;
}
'''
tmp=tempfile.TemporaryDirectory()
root=Path(tmp.name)
lib=None
cc=shutil.which("g++") or shutil.which("c++")
if cc:
    p=subprocess.run([cc,"-x","c++","-","-O2","-std=c++17","-shared","-fPIC","-lgmpxx","-lgmp",
                      "-o",str(root/"p.so")],input=cpp,text=True,capture_output=True)
    if p.returncode==0:
        lib=ctypes.CDLL(str(root/"p.so"))
        lib.chain.argtypes=[ctypes.c_char_p,ctypes.c_char_p,ctypes.POINTER(ctypes.c_int)]
    else: print("compile diagnostic",p.stderr[:1000],flush=True)
print("GMP native",bool(lib),flush=True)

def prim(a):
    while a and not a[-1]: a.pop()
    g=gcd(*a)
    return [v//g for v in a] if g>1 else a

def pychain(a,b):
    a,b=prim(a[:]),prim(b[:])
    vs=[[],[]]
    def add(f):
        l=1 if f[-1]>0 else -1
        vs[0].append(l*(-1)**(len(f)-1))
        vs[1].append(l)
    add(a)
    while b:
        add(b)
        if len(b)==1:
            a=b
            break
        while len(a)>=len(b):
            k=len(a)-len(b)
            g=gcd(a[-1],b[-1])
            q,l=a[-1]//g,b[-1]//g
            if l<0:q,l=-q,-l
            a=[v*l for v in a]
            for j,v in enumerate(b): a[k+j]-=q*v
            while a and not a[-1]: a.pop()
        a,b=b,prim([-x for x in a])
    return (len(a)-1,*(sum(x!=y for x,y in zip(s,s[1:])) for s in vs))

def chain(a,b):
    if lib:
        out=(ctypes.c_int*3)()
        enc=lambda f:" ".join(map(str,f)).encode()
        rc=lib.chain(enc(a),enc(b),out)
        if rc>=0:return tuple(out)
    return pychain(a,b)

import random
rng=random.Random(631)
for d in range(4,25):
    for shared in (False,True):
        a=[rng.randrange(-7,8) for j in range(d)]+[2]
        b=[rng.randrange(-9,10) for j in range(d-2)]+[-3]
        if shared:a,b=[0]+a,[0]+b
        assert chain(a,b)==pychain(a,b)

def gamma(S):
    d=len(S)-1
    g=S[:d//2+1]
    for k in range(len(g)):
        for j in range(k+1,len(g)):
            g[j]-=g[k]*comb(d-2*k,j-k)
    return g

def countroots(g):
    if len(g)==1:return 0,True
    gd,vm,vp=chain(g,[j*g[j] for j in range(1,len(g))])
    if not gd:return vm-vp,True
    from sympy import Poly, symbols, ZZ
    x=symbols('x')
    factors=Poly.from_list(g[::-1],x,domain=ZZ).sqf_list()[1]
    return sum(k*countroots(list(map(int,f.all_coeffs()[::-1])))[0] for f,k in factors),False

for mode in ("sum","split"):
    for family in ("B","A"):
        stats=Counter()
        first_fail=None
        for seq,(w,i,S,O) in enumerate(rows[family],1):
            if mode=="sum":
                d=len(S)-1
                g=prim(gamma(S))
                if not g:
                    stats["zero_slice"]+=1
                    continue
                minus=d-2*(len(g)-1)
                z=0
                while g[0]==0:z+=1;g.pop(0)
                assert min(g)>=0 and minus>=0
                nr,simple=countroots(g)
                neg=2*nr+minus
                actual=max(j for j,v in enumerate(S) if v)
                if z+neg!=actual:
                    print("COUNTEREXAMPLE",w,i,S,"gamma",gamma(S),"negative gamma roots",nr,
                          "0,-1 multiplicities",z,minus,flush=True)
                    raise SystemExit
                stats.update(slices=1,degree=actual,negative=neg,gamma_negative=nr,
                             minus_one=minus,at_zero=z,simple=int(simple and max(z,minus)<=1))
            else:
                E=prim([v-o for v,o in zip(S,O)])
                O=prim(O[:])
                if not E or not O:
                    stats["one_zero"]+=1
                    continue
                if len(E)<len(O):E,O=O,E
                gd,vm,vp=chain(E,O)
                ok=len(E)-len(O)<=1 and abs(vm-vp)==len(E)-1-gd
                stats.update(pairs=1,strict=int(ok and gd==0),weak=int(ok),failed=int(not ok),
                             common_degree=gd)
                if not ok and first_fail is None:
                    first_fail=w,i,gd,vm,vp
                    print("first non-interlacing pair",family,first_fail,flush=True)
            if seq%1000==0 or seq==len(rows[family]) or time.monotonic()-start>267:
                print(mode,family,seq,w,i,dict(stats),"sec",round(time.monotonic()-start,1),flush=True)
            if time.monotonic()-start>267:raise SystemExit
```
