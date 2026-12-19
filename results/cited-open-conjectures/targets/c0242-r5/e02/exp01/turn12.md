```python
from math import comb
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
from itertools import product
import shutil
import subprocess
from sympy import primerange

# Join ternary endpoint assignments at the first prime, then carry each
# actual match through consecutive deeper lattice tests. Do not retain
# an exponentially wide frontier between the joins.
src = r"""
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t;
using L=uint64_t;
struct Pair {int x,y;};
struct Seg {
    int a,b;
};
struct Part {
    int seg;
    U div,mod;
    vector<Pair> sums;
};
struct Stage {
    int p;
    vector<Part> parts;
    vector<int> head,link;
    vector<U> keys;
    int mask;
};
vector<Seg> seg;
vector<Stage> stages;
vector<vector<Pair>> columns;
vector<U> codes, pow3;
int lo,hi,split,firstlen, nstage, wanted, live;
L probes, firstmatches, extensions, maxprobes;
bool cut;
chrono::steady_clock::time_point deadline;

static inline Pair plusp(Pair a,Pair b,int p) {
    int x=a.x+b.x,y=a.y+b.y;
    return {x>=p?x-p:x,y>=p?y-p:y};
}
static inline U key(Pair a,int p){return (U)(a.x*p+a.y);}
static inline U hashkey(U x){ x^=x>>16; x*=0x7feb352dU; return x^(x>>15); }
static inline Pair neg(Pair x,int p){return {x.x?p-x.x:0,x.y?p-x.y:0};}
void table(Stage& s, int g,int start,int len) {
    int p=s.p;
    int count=(int)pow3[len],size=1;
    while(size<count && size<(1<<24)) size*=2;
    s.head.assign(size,-1); s.mask=size-1;
    s.link.resize(count);s.keys.resize(count);
    vector<Pair> v(count);v[0]={0,0};
    for(int j=0;j<len;++j) {
        int f=(int)pow3[j];
        Pair c=columns[g][start+j];
        for(int i=0;i<2*f;++i) v[f+i]=plusp(v[i],c,p);
    }
    for(int i=0;i<count;++i) {
        U k=key(v[i],p);int b=hashkey(k)&s.mask;
        s.keys[i]=k;s.link[i]=s.head[b];s.head[b]=i;
    }
}
void descend(int g,int root) {
    if(cut || ((live>>root)&1)) return;
    if(g==nstage){live|=1<<root;return;}
    if((++extensions&65535)==0 && chrono::steady_clock::now()>deadline) {cut=true;return;}
    Stage& s=stages[g];
    Pair sum={0,0};
    for(auto& t:s.parts) {
        U j=(codes[t.seg]/t.div)%t.mod;
        sum=plusp(sum,t.sums[j],s.p);
    }
    U k=key(neg(sum,s.p),s.p);
    for(int i=s.head[hashkey(k)&s.mask];i>=0;i=s.link[i]) {
        if(s.keys[i]!=k) continue;
        codes[g+1]=i;
        descend(g+1,root);
        if(cut || ((live>>root)&1)) return;
    }
}
void rightwalk(int j,Pair sum,U code) {
    if(cut || live==wanted) return;
    Stage& s=stages[0];
    if(j<firstlen) {
        Pair c=columns[0][j];
        rightwalk(j+1,sum,code);
        sum=plusp(sum,c,s.p);code+=pow3[j-split];
        rightwalk(j+1,sum,code);
        rightwalk(j+1,plusp(sum,c,s.p),code+pow3[j-split]);
        return;
    }
    if(++probes>maxprobes || ((probes&65535)==0 && chrono::steady_clock::now()>deadline)){
        cut=true;return;
    }
    U k=key(neg(sum,s.p),s.p);
    for(int i=s.head[hashkey(k)&s.mask];i>=0;i=s.link[i]) {
        if(s.keys[i]!=k) continue;
        U w=i;
        int r=0;
        if(!w) {r=split;w=code;}
        if(!w) continue;
        while(w%3==0){++r;w/=3;}
        if(r>hi-lo || !((wanted>>r)&1) || ((live>>r)&1)) continue;
        ++firstmatches;
        codes[0]=i;codes[1]=code;
        descend(1,r);
        if(cut || live==wanted) break;
    }
}
int main() {
    int seconds;
    cin>>lo>>hi>>wanted>>nstage>>split>>seconds>>maxprobes;
    pow3={1};for(int i=1;i<=20;++i) pow3.push_back(pow3.back()*3);
    int last=0;
    for(int g=0;g<nstage;++g) {
        Stage s;int end;cin>>s.p>>end;
        vector<Pair> v(end);
        for(auto& x:v) cin>>x.x>>x.y;
        columns.push_back(v);
        if(g==0) {
            firstlen=end;
            seg.push_back({0,split});seg.push_back({split,end});
            table(s,g,0,split);
        } else {
            for(int h=0;h<(int)seg.size();++h) {
                for(int j=seg[h].a;j<seg[h].b;j+=6) {
                    int len=min(6,seg[h].b-j);
                    Part t;t.seg=h;t.div=pow3[j-seg[h].a];t.mod=pow3[len];
                    t.sums.resize(t.mod);t.sums[0]={0,0};
                    for(int e=0;e<len;++e) {
                        int f=pow3[e];
                        for(int i=0;i<2*f;++i)t.sums[f+i]=plusp(t.sums[i],v[j+e],s.p);
                    }
                    s.parts.push_back(move(t));
                }
            }
            seg.push_back({last,end});table(s,g,last,end-last);
        }
        stages.push_back(move(s));last=end;
    }
    codes.resize(nstage+1);
    deadline=chrono::steady_clock::now()+chrono::seconds(seconds);
    rightwalk(split,{0,0},0);
    cout<<cut<<" "<<live<<" "<<probes<<" "<<firstmatches<<" "<<extensions<<"\n";
}
"""
cc=shutil.which("c++")
if not cc:
    print("NO_COMPILER_NO_NEW_RESULT")
    raise SystemExit
tmp=TemporaryDirectory()
directory=Path(tmp.name)
(directory/"j.cc").write_text(src)
exe=str(directory/"j")
subprocess.run([cc,"-std=c++17","-O3",str(directory/"j.cc"),"-o",exe],check=True)

def windows(n,a,maxgap,maxlen):
    jumps=[]
    for p in reversed(list(map(int,primerange(n//2+1,n-a+1)))):
        b=n-p+1
        if b<=a: continue
        if jumps and (b-jumps[-1][1]>maxgap or b-a>maxlen): break
        jumps.append((p,b))
    return jumps

def solve(n,roots,jumps,seconds=32):
    a,z=min(roots),max(roots)
    first=jumps[0][1]-a
    split=min(14,(first+1)//2)
    if first-split>20 or z-a>=29:
        return None
    mask=sum(1<<(r-a) for r in roots)
    args=[a,z,mask,len(jumps),split,seconds,3**(first-split)+1]
    for p,b in jumps:
        t=n-p
        args.extend((p,b-a))
        for j in range(a,b):
            c=(-1)**(j&1)*comb(t,j)%p
            args.extend((c,c*pow(n-2*j,2,p)%p))
    out=subprocess.run([exe],input=" ".join(map(str,args)),text=True,
                       capture_output=True,check=True,timeout=seconds+22).stdout
    cut,live,probes,hits,ext=map(int,out.split())
    admitted={r for r in roots if live>>(r-a)&1}
    return bool(cut),admitted,probes,hits,ext

checks=pos=neg=0
for n in (24,36,52,68):
    for a in range(1,n//2-8):
        js=windows(n,a,10,9)
        if not js or js[-1][1]-a>10: continue
        roots=list(range(a,min(a+3,js[0][1])))
        end=js[-1][1]
        cols=[((-1)**(j&1)*comb(n,j),n-2*j) for j in range(a,end)]
        true=set()
        for x in product((0,1,2),repeat=end-a):
            r=next((a+i for i,u in enumerate(x) if u),None)
            if r not in roots or r in true: continue
            if all(sum(s*c*y**k for s,(c,y) in zip(x,cols))%p==0
                   for p,_ in js for k in (0,2)):
                true.add(r)
        cut,got,*_=solve(n,roots,js)
        assert not cut and got==true,(n,a,got,true)
        checks+=1;pos+=len(got);neg+=len(roots)-len(got)
print("prefix_join_oracles",checks,"local_positive_roots",pos,"negative",neg,flush=True)

n=8194
clusters=[[202],[802],[1674,1675,1676],list(range(2214,2220)),list(range(2572,2578))]
pending={r for cl in clusters for r in cl}
deadline=monotonic()+239
for cl in clusters:
    js=windows(n,cl[0],12,98)
    print("n",n,"roots",cl,"successive_prime_window_ends",
          [(p,b-cl[0]) for p,b in js],flush=True)

# If a wide initial join times out, try the same cluster with the
# outermost bits fixed to zero rather than discarding the partial join.
for trim in (0,2,4):
    for cl in clusters:
        roots=[r for r in cl[trim:] if r in pending]
        if not roots or monotonic()>deadline-5: continue
        a=min(roots);js=windows(n,a,12,98)
        roots=[r for r in roots if r<js[0][1]]
        tic=monotonic()
        result=solve(n,roots,js,max(1,int(min(34,deadline-tic-3))))
        if result is None:
            print("TABLE_SIZE_CUTOFF",roots,flush=True)
            continue
        cut,live,probes,hits,ext=result
        dead=set() if cut else set(roots)-live
        pending-=dead
        print("roots",roots,"exhausted",sorted(dead),"deepest_local_matches",sorted(live),
              "cutoff",cut,"right_half_assignments",probes,"first_prime_matches_tested",hits,
              "later_joins",ext,"seconds",round(monotonic()-tic,2),flush=True)
    if monotonic()>deadline-5 or not pending: break
print("remaining_first_child_pairs",sorted(pending),flush=True)
tmp.cleanup()
```
