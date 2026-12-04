```python
from math import comb
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
from itertools import product
from sympy import primerange
import subprocess
import shutil

# Stream the unmatched half of EVERY long prime gap, not just the first.
# Thus a gap of 18 needs a 3^14-entry table, not a 3^18-entry table.
src = r"""
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t;
using L=uint64_t;
struct P {int x,y;};
P add(P a,P b,int p) {
    int x=a.x+b.x,y=a.y+b.y;
    return {x>=p?x-p:x,y>=p?y-p:y};
}
P neg(P a,int p){return {a.x?p-a.x:0,a.y?p-a.y:0};}
U key(P a,int p){return U(a.x*p+a.y);}
U hashkey(U x){x^=x>>16;x*=0x7feb352dU;return x^(x>>15);}
struct Part {int seg; U div,mod; vector<P> tab;};
struct Seg {int a,b;};
struct Stage {
    int p,begin,middle,end,mask;
    vector<P> col;
    vector<Part> parts;
    vector<int> head,link;
    vector<U> keys;
};
vector<Stage> stages;
vector<Seg> seg;
vector<U> codes,p3;
vector<L> probes,matches;
int live,wanted,rootwidth;
bool cut;
L total;
chrono::steady_clock::time_point deadline;

vector<P> sums(const Stage& s,int a,int b) {
    vector<P> v(p3[b-a]);
    for(int j=a;j<b;++j) {
        int f=int(p3[j-a]);
        for(int i=0;i<2*f;++i) v[f+i]=add(v[i],s.col[j],s.p);
    }
    return v;
}
inline bool timed() {
    return ((++total&65535)==0 && chrono::steady_clock::now()>=deadline) ? (cut=true) : false;
}
void descend(int g,int root);
void stream(int g,int root,int j,P sum,U code) {
    if(cut || live==wanted || (root>=0 && ((live>>root)&1))) return;
    auto& s=stages[g];
    if(j<s.end) {
        auto c=s.col[j];U v=p3[j-s.middle];
        stream(g,root,j+1,sum,code);
        sum=add(sum,c,s.p);
        stream(g,root,j+1,sum,code+v);
        stream(g,root,j+1,add(sum,c,s.p),code+2*v);
        return;
    }
    ++probes[g];
    if(timed()) return;
    U k=key(neg(sum,s.p),s.p);
    for(int i=s.head[hashkey(k)&s.mask];i>=0;i=s.link[i]) {
        if(s.keys[i]!=k) continue;
        int r=root;
        if(!g) {
            U w=i;r=0;
            if(!w) {r=s.middle; w=code;}
            if(!w) continue;
            while(w%3==0){++r;w/=3;}
            if(r>=rootwidth || !((wanted>>r)&1) || ((live>>r)&1)) continue;
        }
        ++matches[g];
        codes[2*g]=U(i);codes[2*g+1]=code;
        descend(g+1,r);
        if(cut || live==wanted || (root>=0 && ((live>>root)&1))) return;
    }
}
void descend(int g,int root) {
    if(g==(int)stages.size()) {live|=1<<root;return;}
    auto& s=stages[g];
    P sum={0,0};
    for(auto& t:s.parts)
        sum=add(sum,t.tab[(codes[t.seg]/t.div)%t.mod],s.p);
    stream(g,root,s.middle,sum,0);
}
int main(){
    int ns,seconds;
    cin>>ns>>wanted>>rootwidth>>seconds;
    p3={1};for(int i=0;i<20;++i)p3.push_back(3*p3.back());
    int last=0;
    for(int g=0;g<ns;++g) {
        Stage s;int width;
        cin>>s.p>>s.end>>width;
        s.begin=last;s.middle=last+width;s.col.resize(s.end);
        if(width>14 || s.end-s.middle>20 || width<=0 || s.middle>s.end) return 2;
        for(auto& c:s.col) cin>>c.x>>c.y;
        for(int h=0;h<(int)seg.size();++h) {
            for(int j=seg[h].a;j<seg[h].b;j+=6) {
                int stop=min(seg[h].b,j+6);
                s.parts.push_back({h,p3[j-seg[h].a],p3[stop-j],sums(s,j,stop)});
            }
        }
        auto vals=sums(s,s.begin,s.middle);
        int size=1;
        while(size<(int)vals.size())size*=2;
        s.mask=size-1;
        s.head.assign(size,-1);
        s.keys.resize(vals.size());s.link.resize(vals.size());
        for(int i=0;i<(int)vals.size();++i) {
            U k=key(vals[i],s.p);
            int b=hashkey(k)&s.mask;
            s.keys[i]=k;s.link[i]=s.head[b];s.head[b]=i;
        }
        seg.push_back({last,s.middle});seg.push_back({s.middle,s.end});
        last=s.end;stages.push_back(move(s));
    }
    codes.resize(2*ns);probes.resize(ns);matches.resize(ns);
    deadline=chrono::steady_clock::now()+chrono::seconds(seconds);
    descend(0,-1);
    cout<<cut<<" "<<live<<"\n";
    for(auto x:probes)cout<<x<<" ";cout<<"\n";
    for(auto x:matches)cout<<x<<" ";cout<<"\n";
}
"""

def prime_chain(n,a,length,ngap):
    js=[]
    for p in reversed(list(map(int,primerange(n//2+1,n-a+1)))):
        b=n-p+1
        if b>a+length or (js and b-js[-1][1]>ngap):
            break
        js.append((p,b))
    return js

def solve(exe,n,roots,js,sec):
    a=min(roots)
    assert max(roots)<js[0][1] and max(roots)-a<30
    mask=sum(1<<(r-a) for r in roots)
    args=[len(js),mask,max(roots)-a+1,sec]
    last=a
    for g,(p,b) in enumerate(js):
        w=b-last
        h=min(14,(w+1)//2 if g==0 else w)
        if g and w>14 and w<18:
            h=13
        assert w-h<=20 and p*p<2**31
        args.extend([p,b-a,h])
        t=n-p
        for j in range(a,b):
            c=(-1)**(j&1)*comb(t,j)%p
            args.extend((c,c*pow(n-2*j,2,p)%p))
        last=b
    result=subprocess.run([exe],input=" ".join(map(str,args)),text=True,
                          capture_output=True,check=True,timeout=sec+20)
    flag,states=map(int,result.stdout.splitlines()[0].split())
    return bool(flag),{r for r in roots if states>>(r-a)&1},result.stdout.splitlines()[1:]

with TemporaryDirectory() as work:
    srcfile=Path(work)/"join.cc"
    exe=str(Path(work)/"join")
    srcfile.write_text(src)
    subprocess.run([shutil.which("c++") or "g++","-std=c++17","-O3",str(srcfile),"-o",exe],check=True)
    nc=pos=neg=0
    for n in (24,36,52,68):
        for a in range(1,n//2-8):
            js=prime_chain(n,a,10,9)
            if not js: continue
            roots=list(range(a,min(a+3,js[0][1])))
            true=set()
            for x in product((0,1,2),repeat=js[-1][1]-a):
                r=next((a+i for i,u in enumerate(x) if u),None)
                if r not in roots or r in true: continue
                if all(sum(s*(-1)**(j&1)*comb(n,j)*(n-2*j)**k
                           for j,s in enumerate(x,a))%p==0 for p,_ in js for k in (0,2)):
                    true.add(r)
            cut,got,_=solve(exe,n,roots,js,4)
            assert not cut and got==true,(n,a,got,true)
            nc+=1;pos+=len(got);neg+=len(roots)-len(got)
    print("streamed_join_oracles",nc,"positive",pos,"negative",neg,flush=True)

    n=8194
    pending={802,2214,2215,2216,2217,2218,2219,2572,2573}
    deadline=monotonic()+240
    for roots,length,sec in [([802],90,60),(list(range(2214,2220)),90,68),
                             ([2572,2573],66,77),(list(range(2216,2220)),100,32),
                             ([2573],65,23)]:
        roots=sorted(set(roots)&pending)
        if not roots or monotonic()>deadline-5: continue
        a=min(roots)
        js=prime_chain(n,a,length,23)
        print("first_pairs",roots,"successive_end_exclusive",[b for p,b in js],flush=True)
        tic=monotonic()
        cut,live,counts=solve(exe,n,roots,js,max(1,int(min(sec,deadline-tic-4))))
        dead=set() if cut else set(roots)-live
        pending-=dead
        print("exhausted",sorted(dead),"local_only",sorted(live),"cutoff",cut,
              "hash_probes_by_prime",counts[0].strip(),"matching_extensions_by_prime",
              counts[1].strip(),"seconds",round(monotonic()-tic,2),flush=True)
    print("child_n",n,"remaining_first_child_pairs",sorted(pending),
          "size_exhausted",not pending,flush=True)
```
