```python
from pathlib import Path
import sys, subprocess, time, json
from itertools import combinations
work = Path("/tmp/octagon_tilt_225zdgxq")
sys.path.insert(0, str(work))
from tilt import *

def orbitkey(T):
    return min(tuple(sorted(tuple(sorted(((a*k+h)%8,(b*k+h)%8))) for a,b in T))
               for k in (-1,1) for h in range(8))
Ts = [T for T in combinations(diags,5) if all(not cross(a,b) for a,b in combinations(T,2))]
keys = sorted(set(map(orbitkey,Ts)))
reps = [extseed] + [T for T in keys if T != orbitkey(extseed)]
assert len(Ts)==132 and len(reps)==12

# Vertex rescaling moves the symbolic edge 07 to any boundary edge.
# At most a reciprocal substitution and an affine-in-q monomial multiplier
# are incurred, neither of which changes the LC sign at positive weights.
for edge in bd:
    rhs=[int(tuple(sorted((i,(i+1)%8)))==edge) for i in range(8)]
    eps=sum((-1)**(7-i)*v for i,v in enumerate(rhs))
    rhs[7]-=eps
    u=[0]
    for v in rhs[:-1]: u.append(v-u[-1])
    assert abs(eps)==1 and all(u[i]+u[(i+1)%8]==rhs[i] for i in range(8))

meta=[]
for n,T in enumerate(reps):
    ch=Chart(T,(0,7),8)
    for a,b,c,d in combinations(range(8),4):
        A=mul(ch.p[a,b],ch.p[c,d]); B=mul(ch.p[a,d],ch.p[b,c])
        for k,v in B.items(): A[k]=A.get(k,0)+v
        assert A==mul(ch.p[a,c],ch.p[b,d])
    vs=[e for e in diags if e not in T]
    active=sum(1<<j for j,(a,b) in enumerate(T) if (a-b)%2)
    lines=[f"{len(vs)} {active}"]
    for i,e in enumerate(vs):
        compatible=sum(1<<j for j,f in enumerate(vs) if not cross(e,f))
        terms=[]
        for k,v in ch.p[e].items():
            xx=ch.coords(k)
            assert max(map(abs,xx))<=3 and sum(x*y for x,y in zip(xx,ch.step))==k
            kk=sum(x*64**j for j,x in enumerate(xx))
            cc=ch.unpack(v)
            assert len(cc)<=2
            terms.extend((kk,r,a) for r,a in enumerate(cc) if a)
        assert sum(a for k,r,a in terms)**8 < 2**31
        lines.append(f"{compatible} {len(terms)}")
        lines.extend(f"{k} {r} {a}" for k,r,a in terms)
    (work/f"in{n}").write_text("\n".join(lines)+"\n")
    meta.append([T,vs])
(work/"meta.json").write_text(json.dumps(meta))
src=r'''
#include <iostream>
#include <array>
#include <vector>
#include <unordered_map>
#include <unordered_set>
#include <algorithm>
#include <cstdint>
using namespace std;
using I=int64_t;
struct CF { uint32_t v[9]={}; int lo=9,hi=-1; };
using P=unordered_map<I,CF>;
struct Term { I k; int r,a; };
int nv,active,compat[20],pathv[8],choosev[17][17];
vector<Term> vs[20];
I polys=0, mixedpolys=0, rows=0, triples=0, mixedtrip=0, zeros=0, folds=0, isolate=0;
I offset=0,st[5];
void details(const char *tag,int dep,int j,I k){
    cout<<tag<<" "<<dep;
    for(int i=0;i<dep;i++) cout<<" "<<pathv[i];
    cout<<" "<<j;
    for(int a=0;a<5;a++) cout<<" "<<(((k+offset)/st[a])%64-32);
}
bool halfline(const I *h,int n,bool rev){
    for(int j=0;j<=n;j++){
        __int128 t=0;
        for(int i=j;i<=n;i++) t+=(__int128)choosev[i][j]*h[rev?n-i:i];
        if(t<0) return false;
    }
    return true;
}
void test(const CF& l,const CF& c,const CF& r,int dep,int j,I key){
    triples++;
    I h[17]={};
    for(int a=c.lo;a<=c.hi;a++) if(c.v[a]){
        h[2*a]+=(I)c.v[a]*c.v[a];
        for(int b=a+1;b<=c.hi;b++) h[a+b]+=2*(I)c.v[a]*c.v[b];
    }
    for(int a=l.lo;a<=l.hi;a++) if(l.v[a])
        for(int b=r.lo;b<=r.hi;b++) h[a+b]-=(I)l.v[a]*r.v[b];
    int lo=min(2*c.lo,l.lo+r.lo),hi=max(2*c.hi,l.hi+r.hi);
    while(lo<=hi && h[lo]==0) lo++;
    if(lo>hi){zeros++;return;}
    while(h[hi]==0) hi--;
    if(*min_element(h+lo,h+hi+1)>=0) return;
    mixedtrip++;
    if(halfline(h+lo,hi-lo,false) && halfline(h+lo,hi-lo,true)){folds++;return;}
    isolate++;
    details("ISO",dep,j,key);
    for(int i=0;i<=hi;i++) cout<<" "<<h[i];
    cout<<endl;
}
void check(const P& p,int dep){
    polys++;
    mixedpolys+=pathv[0]!=pathv[dep-1];
    for(int j=0;j<5;j++) if(active>>j&1){
        I s=st[j];
        unordered_set<I> starts;
        starts.reserve(p.size());
        for(const auto &[k,v]:p) if(!p.count(k-s)){
            int q=((k+offset)/s)%64-32;
            if(!starts.insert(k-q*s).second){
                details("GAP",dep,j,k);cout<<endl;exit(2);
            }
            rows++;
            auto c=p.find(k+s);
            if(c==p.end()) continue;
            const CF *l=&v;
            I pos=k+s;
            for(auto r=p.find(pos+s);r!=p.end();r=p.find(pos+s)){
                test(*l,c->second,r->second,dep,j,pos);
                l=&c->second;c=r;pos+=s;
            }
        }
    }
}
void grow(const P& p,int avail,int dep){
    for(int mask=avail;mask;mask&=mask-1){
        int i=__builtin_ctz((unsigned)mask);
        P child;child.reserve(2*p.size()+16);
        for(const auto &[k,v]:p)
            for(const auto &z:vs[i]){
                CF &u=child[k+z.k];
                u.lo=min(u.lo,v.lo+z.r);u.hi=max(u.hi,v.hi+z.r);
                for(int b=v.lo;b<=v.hi;b++) u.v[b+z.r]+=v.v[b]*z.a;
            }
        pathv[dep]=i;
        check(child,dep+1);
        if(dep+1<8) grow(child,mask&compat[i],dep+1);
    }
}
int main(){
    for(int i=0;i<=16;i++){
        choosev[i][0]=choosev[i][i]=1;
        for(int j=1;j<i;j++) choosev[i][j]=choosev[i-1][j-1]+choosev[i-1][j];
    }
    cin>>nv>>active;
    for(int i=0;i<nv;i++){
        int n;cin>>compat[i]>>n;
        for(int j=0;j<n;j++){Term z;cin>>z.k>>z.r>>z.a;vs[i].push_back(z);}
    }
    for(int i=0;i<5;i++){st[i]=I(1)<<(6*i);offset+=32*st[i];}
    P root;root[0].lo=root[0].hi=0;root[0].v[0]=1;
    grow(root,(1<<nv)-1,0);
    cout<<"DONE "<<polys<<" "<<mixedpolys<<" "<<rows<<" "<<triples<<" "<<mixedtrip
        <<" "<<zeros<<" "<<folds<<" "<<isolate<<endl;
}
'''
(work/"scan.cc").write_text(src)
subprocess.run(["g++","-std=c++17","-O3","-o",str(work/"scan"),str(work/"scan.cc")],check=True)
runner=r'''
import subprocess,time,sys,json
from pathlib import Path
from tilt import negpositive
work=Path(__file__).resolve().parent
def run(n):
    t=time.monotonic()
    with (work/f"in{n}").open() as inp, (work/f"log{n}").open("w") as log:
        proc=subprocess.Popen([str(work/"scan")],stdin=inp,stdout=subprocess.PIPE,text=True)
        try:
            for line in proc.stdout:
                a=line.split()
                if a[0]=="ISO":
                    d=int(a[1]); h=tuple(map(int,a[8+d:]))
                    if not negpositive(h): continue
                    print("NEGATIVE",n,line.strip(),flush=True)
                    log.write("NEGATIVE "+line)
                    return False
                log.write(line)
                print("seed",n,line.strip(),"seconds",round(time.monotonic()-t,2),flush=True)
                if a[0]=="GAP": return False
            if proc.wait()!=0: raise RuntimeError("scanner failed")
            return True
        finally:
            if proc.poll() is None: proc.kill();proc.wait()
if __name__=="__main__":
    for n in map(int,sys.argv[1:]):
        if not run(n): break
'''
(work/"runscan.py").write_text(runner)
print("DONE fields: products, mixed products, unforced nonempty slices, positive-flank triples, determinants with a negative coefficient, identically zero, two-halfline certificates, root-isolation calls",flush=True)
print("symbolic Ptolemy identities verified:",70*len(reps),flush=True)
subprocess.run([sys.executable,str(work/"runscan.py"),"0","1"],check=True)
```
