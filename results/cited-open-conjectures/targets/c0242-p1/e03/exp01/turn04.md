```python
import base64, zlib, tempfile, subprocess, shutil, sys
from pathlib import Path

cpp = r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
using I=uint32_t;
constexpr U one=0x0001000100010001ULL;
I p;
U bias;
U add(U x,U y){U s=x+y;return s-(((s+bias)&(one<<15))>>15)*p;}
U input(){U s=0,x;for(int h=0;h<4;++h){cin>>x;s|=x<<(16*h);}return s;}
U hashv(U x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
vector<U> sums(const vector<U>& a,int first,int last){
    vector<U> v(size_t(1)<<(last-first));
    for(int i=first;i<last;i++){size_t m=size_t(1)<<(i-first);
        for(size_t j=0;j<m;j++)v[m+j]=add(v[j],a[i]);}
    return v;
}
struct Strip{
    int k;vector<U> hi,lo;vector<I> id,off;
    Strip(const vector<U>& a):k(a.size()/2),hi(sums(a,k,a.size())),off(p+1){
        auto v=sums(a,0,k);lo.resize(v.size());id.resize(v.size());
        for(U x:v)++off[(x&65535)+1];
        for(I i=1;i<=p;i++)off[i]+=off[i-1];
        auto pos=off;
        for(I j=0;j<v.size();j++){I t=pos[v[j]&65535]++;lo[t]=v[j];id[t]=j;}
    }
    template<class F> void visit(int l,int r,U shift,F emit)const{
        for(I i=0;i<hi.size();i++){
            U v=add(hi[i],shift);int x=v&65535;
            for(int t:{0,int(p)}){
                int a=max(0,l-x+t),b=min(int(p),r-x+t);
                if(a<b)for(I j=off[a];j<off[b];j++)emit(add(v,lo[j]),(i<<k)|id[j]);
            }
        }
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int g,T,l0,r0;cin>>p>>g>>T>>l0>>r0;bias=one*(32768-p);
    vector<U>a(g),b(g),ts(T);
    for(U&x:a)x=input();for(U&x:b)x=input();for(U&x:ts)x=input();
    Strip L(a),R(b);
    int width=max(U(1),min(U(p),(U(p)<<17)/(U(1)<<g)));
    vector<U> base,keys;vector<I> idx,ids;
    for(int l=l0;l<r0;l+=width){int r=min(l+width,r0);
        base.clear();idx.clear();
        L.visit(l,r,0,[&](U x,I i){base.push_back(x);idx.push_back(i);});
        if(base.empty())continue;
        size_t cap=2;while(2*cap<3*base.size())cap*=2;
        keys.assign(cap,~U(0));ids.resize(cap);
        for(size_t i=0;i<base.size();i++){
            size_t j=hashv(base[i])&(cap-1);
            while(keys[j]!=~U(0))j=(j+1)&(cap-1);
            keys[j]=base[i];ids[j]=idx[i];
        }
        for(int t=0;t<T;t++)R.visit(l,r,ts[t],[&](U x,I y){
            size_t j=hashv(x)&(cap-1);
            while(keys[j]!=~U(0)){if(keys[j]==x)cout<<t<<' '<<ids[j]<<' '<<y<<'\n';j=(j+1)&(cap-1);}
        });
    }
}
'''
driver = r'''
import subprocess, sys
from pathlib import Path
from math import isqrt
from time import monotonic
from functools import lru_cache

def run(exe,old,stop,secs=255,part=0,parts=1):
    n,N=8194,8191
    ps=[p for p in range(N,4098,-2) if all(p%q for q in range(3,isqrt(p)+1,2))]
    assert old in ps and stop in ps and 0<=part<parts
    print("Gaps >=28 (old, next, following gap):",
          [(a,b,b-c) for a,b,c in zip(ps,ps[1:],ps[2:]) if a-b>=28],flush=True)
    W=[1]
    for j in range(N): W.append(-W[-1]*(N-j)//(j+1))
    def canonical(p):
        d=n+1-p; u=((1<<d)-1)//3
        assert d%2==0
        return {(0,0),(2*u,u)}
    out=sorted(canonical(old))
    first=old
    started=monotonic()
    last_anchor=old
    for p in ps[ps.index(old)+1:ps.index(stop)+1]:
        d,D=n+1-old,n+1-p
        g=D-d
        # The right block enters with a minus sign and reversed window order:
        # W[N-j]=-W[j]. Every unexposed coefficient is zero modulo p.
        v=[x%p for x in W[:D]]
        A=[tuple(v[i-h] if i>=h else 0 for h in range(4)) for i in range(D)]
        assert all(not x for x in v[N-p+1:])
        E=[sum(x<<(32*h) for h,x in enumerate(row)) for row in A]
        cut=max(0,d-36)
        def weight(mask,start):
            x=0
            while mask:
                b=mask&-mask;x+=E[start+b.bit_length()-1];mask^=b
            return x
        @lru_cache(None)
        def prefix(mask): return weight(mask,0)
        def vector(mask):
            x=prefix(mask&((1<<cut)-1))+weight(mask>>cut,cut)
            return tuple((x>>(32*h))&0xffffffff for h in range(4))
        groups={}
        for L,R in out:
            a,b=vector(L),vector(R)[::-1]
            t=tuple((y-x)%p for x,y in zip(a,b))
            groups.setdefault(t,[]).append((L,R))
        ts=list(groups)
        lo,hi=(part*p//parts,(part+1)*p//parts) if old==first else (0,p)
        work=(1+len(ts))*(1<<g)*(hi-lo)/p
        rem=secs-(monotonic()-started)
        if work>150_000_000:
            print("JOIN",old,p,"gap",g,"parents",len(out),"targets",len(ts),
                  "first-coordinate range",lo,hi,"entries/probes",round(work),flush=True)
        if rem<2 or work>max(1,rem)*110_000_000:
            print("STOP before",p,"last complete",old,len(out),"last canonical anchor",last_anchor,flush=True)
            return
        rows=A[d:]+[a[::-1] for a in A[d:]]+ts
        text=f"{p} {g} {len(ts)} {lo} {hi}\n"+"\n".join(" ".join(map(str,row)) for row in rows)+"\n"
        try:
            s=subprocess.run([exe],input=text,text=True,capture_output=True,check=True,timeout=rem).stdout
        except subprocess.TimeoutExpired:
            print("TIME LIMIT at",p,"last complete",old,len(out),"last canonical anchor",last_anchor,flush=True)
            return
        new=[]
        for line in s.splitlines():
            t,x,y=map(int,line.split())
            new.extend((L|(x<<d),R|(y<<d)) for L,R in groups[ts[t]])
        assert len(new)==len(set(new))
        if parts==1: assert canonical(p)<=set(new)
        if set(new)==canonical(p):last_anchor=p
        if g>=22 or len(out)!=2 or len(new)!=2 or p==stop:
            print("DONE",p,"gap",g,"parents",len(out),"survivors",len(new),
                  "canonical",len(canonical(p)&set(new)),"seconds",round(monotonic()-started,1),flush=True)
        out=new;old=p
        if not out:
            print("No continuation of this slice.");break
    print("END",old,len(out),"canonical members",
          [i for i,v in enumerate(sorted(canonical(old))) if v in out],
          "last canonical anchor",last_anchor,flush=True)
    if old==4099:
        checked=hits=0
        for L,R in out:
            exterior=[i for i in range(4096) if L>>i&1]+[n-i for i in range(4096) if R>>i&1]
            for mask in range(8):
                support=exterior+[4096+i for i in range(3) if mask>>i&1]
                S=tuple(sum(W[k-h] for k in support if 0<=k-h<=N) for h in range(4))
                checked+=1
                if support and not any(S):
                    hits+=1;print("COUNTEREXAMPLE:",n,sorted(support),S)
        print("Integer completions:",checked,"nonconstant hits:",hits)
'''
# The sandbox restarts between turns. Print the exact reusable engine, not a local path.
engine = "cpp="+repr(cpp)+"\n"+driver+r'''
import shutil,tempfile
def experiment(*args):
    with tempfile.TemporaryDirectory() as w:
        src=Path(w)/"j.cpp";exe=Path(w)/"join";src.write_text(cpp)
        subprocess.run([shutil.which("c++"),"-O3","-std=c++17",str(src),"-o",str(exe)],check=True)
        run(str(exe),*args)
'''
print("ENGINE:", base64.b85encode(zlib.compress(engine.encode(),9)).decode(), flush=True)
exec(engine)
# The two masks at 7789 are identifiable without a checkpoint: the zero pair
# and left-odd/right-even pass pointwise at every odd prime, and the count was two.
experiment(7789, 6917, 268)
```
