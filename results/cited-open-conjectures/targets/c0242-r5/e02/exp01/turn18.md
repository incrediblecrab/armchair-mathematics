```python
from math import comb, gcd
from itertools import product
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
from collections import defaultdict, Counter
from sympy import primerange, isprime
import subprocess

# Use primitive difference rows before projecting. For n=8195,8196,
# their reductions at 2 and 8191 both have very small endpoint support.
def edge_oracle(n):
    p=8191
    assert isprime(p)
    d=n-3
    c=1
    sparse={q:[] for q in (2,p)}
    for k in range(d+1):
        for q in sparse:
            w=(-c if k&1 else c)%q
            if w:sparse[q].append((k,w))
        c=c*(d-k)//(k+1)
    K=sorted({k+i for row in sparse.values() for k,w in row for i in range(4)})
    ok=[]
    for bits in product((0,1),repeat=len(K)):
        F=dict(zip(K,bits))
        if all(sum(w*F[k+i] for k,w in row)%q==0
               for q,row in sparse.items() for i in range(4)):
            ok.append(F)
    return K,ok

K,ok=edge_oracle(8195)
bad=[f for f in ok if f[0]==f[8195]==0 and (f[1] or f[8194])]
assert not bad
print("n 8195 primitive_endpoint_support",K,"tested",2**len(K),
      "congruent",len(ok),"compatible_with_last_unresolved_root",len(bad),
      "SIZE_EXHAUSTED",flush=True)
K,ok=edge_oracle(8196)
bad=[f for f in ok if f[0]==1 and f[8196]==0 and (not f[1] or f[8195])]
print("n 8196 primitive_endpoint_support",K,"tested",2**len(K),
      "congruent",len(ok),"remaining_endpoint_patterns",
      [tuple(f[k] for k in K) for f in bad],flush=True)
assert len(bad)==1
f=bad[0]
ell=0
while ell in f and 8196-ell in f and f[ell]==1-(ell&1) and f[8196-ell]==(ell&1):
    ell+=1
print("forced_alternating_pairs",ell,flush=True)

# Re-root the same two-ended search at the first deviation from those
# alternating pairs. S_i counts the mismatches (0,1,2). Odd moments say
# sum c_i z_i^h S_i = sum c_i z_i^h, h=1,3, c_i=binom(n,i).
# The center drops out; the entirely alternating case has nonzero target.
def suffix(n,ell,cap):
    V=[];c=1;m=n//2
    for j in range(m):
        z=n-2*j
        V.append((c*z,c*z**3))
        c=c*(n-j)//(j+1)
    target=tuple(map(sum,zip(*V)))
    assert target[0]>0
    H=[None]*(m+1);g=t=u=0
    sx=sy=0
    H[m]=(0,0,0,0,0)
    for i in reversed(range(m)):
        x,y=V[i];sx+=2*x;sy+=2*y
        if g:
            h=gcd(g,x);v=g//h;w=x//h;z=y//h
            b=pow(w,-1,v) if v>1 else 0
            u=gcd(v*u,v*(z-w*t))
            t=(1-b*w)*t+b*z
            if u:t%=u
            g=h
        else:
            g=x;t=y//x
        H[i]=g,t,u,sx,sy
    def allowed(x,y,row):
        g,t,u,sx,sy=row
        if not (0<=x<=sx and 0<=y<=sy):return False
        if not g:return not (x or y)
        if x%g or y%g:return False
        z=y//g-t*(x//g)
        return not (z%u if u else z)
    def classify(a):
        if not allowed(*target,H[a]):return "dead"
        cur={target}
        for j in range(a,m):
            new=set();v,w=V[j]
            for x,y in cur:
                for s in range(int(j==a),3):
                    xx,yy=x-s*v,y-s*w
                    if not (xx or yy):return "projected_match"
                    if allowed(xx,yy,H[j+1]):
                        new.add((xx,yy))
                        if len(new)>cap:return "cut"
            if not new:return "dead"
            cur=new
        raise AssertionError
    stats=Counter();opened=set()
    for a in range(ell,m):
        st=classify(a);stats[st]+=1
        if st!="dead":opened.add(a)
    return opened,stats

src=r"""
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t;using L=uint64_t;
struct P{int x,y;};
P add(P a,P b,int p){int x=a.x+b.x,y=a.y+b.y;return{x>=p?x-p:x,y>=p?y-p:y};}
P neg(P a,int p){return{a.x?p-a.x:0,a.y?p-a.y:0};}
U key(P z,int p){return z.x*p+z.y;}
U hashk(U x){x^=x>>16;x*=0x7feb352dU;return x^(x>>15);}
struct Part{int k;U div,mod;vector<P> tab;};
struct S{int p,a,b,h,mask;bool ready=false;vector<P> c;vector<Part> parts;vector<int> head,link;vector<U> keys;};
vector<S> ss;vector<pair<int,int>> seg;vector<U> codes;U p3[21];L slots,probes,want,live;
bool cut;chrono::steady_clock::time_point deadline;
vector<P> sums(S& s,int a,int b){vector<P> v(p3[b-a]);
 for(int j=a;j<b;++j){int k=p3[j-a];for(int i=0;i<2*k;++i)v[i+k]=add(v[i],s.c[j],s.p);}return v;}
void prep(int g){S& s=ss[g];if(s.ready)return;s.ready=true;
 if((slots+=p3[s.h-s.a])>16800000){cut=true;return;}
 for(int k=0;k<2*g;++k)for(int j=seg[k].first;j<seg[k].second;j+=6){
  int b=min(seg[k].second,j+6);s.parts.push_back({k,p3[j-seg[k].first],p3[b-j],sums(s,j,b)});}
 auto v=sums(s,s.a,s.h);int size=1;while(size<(int)v.size())size*=2;
 s.mask=size-1;s.head.assign(size,-1);s.keys.resize(v.size());s.link.resize(v.size());
 for(int i=0;i<(int)v.size();++i){U k=key(v[i],s.p);int b=hashk(k)&s.mask;
  s.keys[i]=k;s.link[i]=s.head[b];s.head[b]=i;}}
void visit(int,int);
void stream(int g,int r,int j,P z,U w){if(cut||live==want||(r>=0&&((live>>r)&1)))return;
 S& s=ss[g];if(j<s.b){U f=p3[j-s.h];P c=s.c[j];stream(g,r,j+1,z,w);
  z=add(z,c,s.p);stream(g,r,j+1,z,w+f);stream(g,r,j+1,add(z,c,s.p),w+2*f);return;}
 if(!(++probes&65535)&&chrono::steady_clock::now()>=deadline){cut=true;return;}
 U k=key(neg(z,s.p),s.p);
 for(int i=s.head[hashk(k)&s.mask];i>=0;i=s.link[i]){if(s.keys[i]!=k)continue;
  int root=r;if(!g){U v=i;root=0;if(!v){v=w;root=s.h;}if(!v)continue;
   while(v%3==0){++root;v/=3;}if(!((want>>root)&1)||((live>>root)&1))continue;}
  codes[2*g]=i;codes[2*g+1]=w;visit(g+1,root);
  if(cut||live==want||(r>=0&&((live>>r)&1)))return;}}
void visit(int g,int r){if(g==(int)ss.size()){live|=1ULL<<r;return;}
 prep(g);if(cut)return;S& s=ss[g];P z={0,0};
 for(auto& t:s.parts)z=add(z,t.tab[(codes[t.k]/t.div)%t.mod],s.p);stream(g,r,s.h,z,0);}
int main(){int ns,ms;cin>>ns>>want>>ms;p3[0]=1;for(int i=1;i<=20;++i)p3[i]=3*p3[i-1];
 int last=0;for(int g=0;g<ns;++g){S s;int h;cin>>s.p>>s.b>>h;s.a=last;s.h=last+h;
 if(h<1||h>15||s.b-s.h>20||s.h>s.b)return 2;s.c.resize(s.b);for(auto& x:s.c)cin>>x.x>>x.y;
 seg.push_back({last,s.h});seg.push_back({s.h,s.b});last=s.b;ss.push_back(move(s));}
 codes.resize(ns*2);deadline=chrono::steady_clock::now()+chrono::milliseconds(ms);
 visit(0,-1);cout<<cut<<" "<<live<<" "<<probes<<"\n";}
"""

def jumps(n):
    return [(int(p),n-int(p)+1) for p in reversed(list(primerange(n//2+1,n+1)))]

def job(exe,n,rs,js,sec):
    a=min(rs)
    assert max(rs)<js[0][1] and max(rs)-a<40
    args=[len(js),sum(1<<(r-a) for r in rs),max(1,int(sec*1000))]
    last=a
    for g,(p,b) in enumerate(js):
        # The target vanishes: binom(t,j) is symmetric in j,t-j and
        # (n-2j)^h is antisymmetric mod p for both odd h.
        t=n-p;w=b-last
        h=min(15,(w+1)//2 if not g else min(13,w))
        assert w-h<=20 and p*p<2**31
        args.extend([p,b-a,h]);c=1;cols=[]
        for j in range(t,a-1,-1):
            z=(n-2*j)%p;x=c*z%p
            cols.append((x,x*z*z%p))
            c=c*j*pow(t-j+1,-1,p)%p
        for xy in reversed(cols):args.extend(xy)
        last=b
    result=subprocess.run([exe],input=" ".join(map(str,args)),text=True,
                          capture_output=True,check=True,timeout=sec+10)
    cut,live,work=map(int,result.stdout.split())
    return bool(cut),{r for r in rs if live>>(r-a)&1},work

with TemporaryDirectory() as work:
    fil=Path(work)/"alt.cc";exe=str(Path(work)/"alt")
    fil.write_text(src)
    subprocess.run(["c++","-std=c++17","-O3",str(fil),"-o",exe],check=True)
    jobs=pos=neg=0
    for n in (24,36,52,68):
        js0=jumps(n)
        for a in range(1,n//2-3,2):
            js=[(p,b) for p,b in js0 if a<b<=a+8]
            if not js:continue
            rs=list(range(a,min(a+3,js[0][1])))
            true=set()
            for s in product((0,1,2),repeat=js[-1][1]-a):
                r=next((a+i for i,v in enumerate(s) if v),None)
                if r not in rs or r in true:continue
                if all((sum(v*comb(n,j)*(n-2*j)**h for j,v in enumerate(s,a))
                        -sum(comb(n,j)*(n-2*j)**h for j in range(n//2)))%p==0
                       for h in (1,3) for p,_ in js):
                    true.add(r)
            cut,live,_=job(exe,n,rs,js,2)
            assert not cut and live==true
            pos+=len(live);neg+=len(rs)-len(live);jobs+=1
    print("alternating_root_block_oracles",jobs,"positive",pos,"negative",neg,flush=True)
    n=8196; pending,stats=suffix(n,ell,12)
    print("alternate_baseline_exact_suffix",dict(stats),"remaining",len(pending),flush=True)
    deadline=monotonic()+229
    js0=jumps(n)
    for fw,gap,sec in ((22,12,0.4),(28,20,1.2),(35,25,76)):
        groups=defaultdict(list)
        for a in pending:
            q=next((i for i,(_,b) in enumerate(js0) if b>a),None)
            if q is not None and js0[q][1]-a<=fw:groups[q].append(a)
        stats=Counter()
        for q,rs in sorted(groups.items(),key=lambda z:js0[z[0]][1]-min(z[1])):
            if monotonic()>deadline-3:break
            j=q+1
            while j<len(js0) and js0[j][1]-min(rs)<=106 and js0[j][1]-js0[j-1][1]<=gap:j+=1
            cut,live,num=job(exe,n,rs,js0[q:j],min(sec,deadline-monotonic()-1))
            stats["jobs"]+=1;stats["cut"]+=cut;stats["probes"]+=num
            if not cut:
                dead=set(rs)-live;pending-=dead;stats["excluded"]+=len(dead)
        print("n",n,"alternate_first_window",fw,"stats",dict(stats),
              "remaining",len(pending),sorted(pending) if len(pending)<80 else "",flush=True)
        if not pending or monotonic()>deadline-3:break
```
