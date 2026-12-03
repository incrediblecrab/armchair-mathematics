```python
from itertools import combinations
from math import comb, prod
from collections import Counter, defaultdict
from pathlib import Path
import subprocess, tempfile, time

# Compile a sparse product-binomial-basis calculator. Its only polynomial
# operation is multiplication by c + g[a] + ... + g[b-1].
work = Path(tempfile.mkdtemp(prefix="sgs_rank5_", dir=".")).resolve()
exe = work / "groups"
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Z = __int128_t;
string dec(Z x) {
    if (x<0) return "-"+dec(-x);
    if (!x) return "0";
    string s;
    while(x) { s.push_back('0'+int(x%10)); x/=10; }
    reverse(s.begin(),s.end()); return s;
}
struct Mon {
    uint32_t bits;
    array<int,8> up{};
    array<unsigned char,9> pref{};
};
struct Term { Z v,w; int id; };
using Poly=vector<Term>;
struct Engine {
    int p,epoch=0;
    vector<Mon> tab;
    vector<Z> av,aw;
    vector<int> stamp,touched;
    void enumerate(int i,int rem,uint32_t bits) {
        if(i==p-1) {tab.push_back({bits|(uint32_t(rem)<<(4*i))}); return;}
        for(int q=0;q<=rem;q++) enumerate(i+1,rem-q,bits|(uint32_t(q)<<(4*i)));
    }
    Engine(int p):p(p) {
        for(int d=0;d<=14;d++) enumerate(0,d,0);
        unordered_map<uint32_t,int> ids;
        ids.reserve(tab.size()*2);
        for(int i=0;i<(int)tab.size();i++) ids[tab[i].bits]=i;
        for(auto &m:tab) {
            for(int t=0;t<p;t++) m.pref[t+1]=m.pref[t]+((m.bits>>(4*t))&15);
            if(m.pref[p]<14) for(int t=0;t<p;t++)
                m.up[t]=ids.at(m.bits+(uint32_t(1)<<(4*t)));
        }
        av.resize(tab.size()); aw.resize(tab.size()); stamp.resize(tab.size());
    }
    void begin() { ++epoch; touched.clear(); }
    template<bool dual>
    void add(int i,Z v,Z w) {
        if(stamp[i]!=epoch) {
            stamp[i]=epoch; touched.push_back(i); av[i]=v;
            if constexpr(dual) aw[i]=w;
        } else {
            av[i]+=v;
            if constexpr(dual) aw[i]+=w;
        }
    }
    template<bool dual>
    void apply(const Poly& A,int a,int b,int c,int dc) {
        for(auto &t:A) {
            auto &m=tab[t.id];
            int z=c+m.pref[b]-m.pref[a];
            add<dual>(t.id,t.v*z,dual?t.w*z+t.v*dc:0);
            for(int u=a;u<b;u++) {
                int f=1+m.pref[u+1]-m.pref[u];
                add<dual>(m.up[u],t.v*f,dual?t.w*f:0);
            }
        }
    }
    template<bool dual>
    Poly finish() {
        Poly B; B.reserve(touched.size());
        for(int i:touched) if(av[i] || (dual && aw[i]))
            B.push_back({av[i],dual?aw[i]:0,i});
        return B;
    }
};
struct Edge { int from,a,b,c,dc; };
using Edges=map<int,vector<Edge>>;
using DP=map<int,Poly>;
template<bool dual>
void step(Engine &E,DP &dp,const Edges &edges) {
    DP next;
    for(auto &[key,ins]:edges) {
        E.begin();
        for(auto &e:ins) E.apply<dual>(dp.at(e.from),e.a,e.b,e.c,e.dc);
        next[key]=E.finish<dual>();
    }
    dp.swap(next);
}
int kval(int k,int i) {return (k>>(3*i))&7;}
int choose(int n,int q) {
    if(q>n) return 0;
    int a=1; for(int i=1;i<=q;i++) a=a*(n-i+1)/i;
    return a;
}
template<bool three>
void calculate(Engine &E,const array<int,5>& J,const vector<int>& H) {
    DP dp{{0,{{1,0,0}}}};
    for(int t=0;t<(int)H.size();t++) {
        int h=H[t]; bool more=t+1<(int)H.size() && H[t+1]==h;
        Edges edges;
        for(auto &[key,A]:dp) {
            int k=key&32767, first=key>>15;
            for(int i=first;i<5;i++) if(J[i]>h) {
                int ki=kval(k,i), flag=more?(i+1)<<15:0;
                edges[(k+(1<<(3*i)))|flag].push_back({key,h,J[i],J[i]-h+ki,0});
                if(ki) edges[k|flag].push_back({key,0,0,-ki,0});
            }
        }
        step<false>(E,dp,edges);
    }
    // Endpoint weights are now summed. The terminal dual propagates
    // (Delta, 10 Delta - directional_derivative_along_k Delta).
    if constexpr(three)
        for(auto &[k,A]:dp) for(auto &t:A) t.w=10*t.v;
    for(int j=4;j>0;j--) for(int i=j-1;i>=0;i--) {
        Edges edges;
        for(auto &[k,A]:dp) {
            int dk=kval(k,j)-kval(k,i), dest=k;
            if(i==0) dest=(j==1)?0:k&((1<<(3*j))-1);
            edges[dest].push_back({k,J[i],J[j],J[j]-J[i]+dk,-dk});
        }
        step<three>(E,dp,edges);
    }
    const Poly &A=dp.at(0);
    int pos=0,neg=0;
    Z negval=0,base=0,check=0,small=0,big=0;
    uint32_t negq=0;
    for(auto &t:A) {
        Z c=three?t.w:t.v;
        if(!c) continue;
        if(c<0) { neg++; if(c<negval) {negval=c;negq=E.tab[t.id].bits;} }
        if(c>0) { pos++; if(!small || c<small) small=c; if(c>big) big=c; }
        if(t.id==0) base=c;
        int mult=1;
        for(int i=0;i<E.p;i++)
            mult*=choose(1+i%3,(E.tab[t.id].bits>>(4*i))&15);
        check+=mult*c;
    }
    cout<<pos<<" "<<neg<<" "<<dec(base)<<" "<<dec(check)<<" "
        <<dec(small)<<" "<<dec(big)<<" "<<negq<<" "<<dec(negval)<<"\n";
}
int main() {
    ios::sync_with_stdio(false); cin.tie(nullptr);
    map<int,Engine> tables;
    int s;
    while(cin>>s) {
        array<int,5> J; for(int &j:J) cin>>j;
        vector<int> H(s); for(int &h:H) cin>>h;
        auto &E=tables.try_emplace(J[4],J[4]).first->second;
        if(s==3) calculate<true>(E,J,H); else calculate<false>(E,J,H);
    }
}
'''
subprocess.run(["c++", "-std=c++17", "-O3", "-x", "c++", "-", "-o", str(exe)],
               input=src, text=True, check=True)

def compositions(n):
    if n == 0:
        yield ()
    for i in range(1, n+1):
        for rest in compositions(n-i):
            yield (i,)+rest

def chambers(s):
    for mult in compositions(s):
        for d in range(5, 6+len(mult)):
            for cols in combinations(range(d-1), 4):
                J = cols+(d-1,)
                free = set(range(d))-set(J)
                for tied in combinations(cols, len(mult)-len(free)):
                    H = sorted(free.union(tied))
                    if all(sum(j>h for j in J)>=m for h,m in zip(H,mult)):
                        yield J, tuple(h for h,m in reversed(list(zip(H,mult))) for _ in range(m))

def scalar(J,H,g):
    levels=[1]
    for v in g:
        levels.append(levels[-1]+1+v)
    J=tuple(levels[j] for j in J)
    marks=Counter(levels[h] for h in H)
    dp={(0,)*5:1}
    for h,m in sorted(marks.items(),reverse=True):
        new=defaultdict(int)
        for k,wt in dp.items():
            for cols in combinations([i for i in range(5) if J[i]>h],m):
                for mask in range(1<<m):
                    end=list(k)
                    w=wt
                    for t,i in enumerate(cols):
                        if mask>>t&1:
                            end[i]+=1
                            w*=J[i]-h+k[i]
                        else:
                            w*=-k[i]
                    if w:
                        new[tuple(end)]+=w
        dp=new
    total=0
    for k,w in dp.items():
        v,z=1,0
        for a,b in combinations(range(5),2):
            d=J[b]-J[a]
            f=d+k[b]-k[a]
            v,z=v*f,z*f+v*d
        total+=w*(z if len(H)==3 else v)
    return total

print("Executable for later batches:",exe,flush=True)
start=time.monotonic()
for s in (3,4):
    allcases=list(chambers(s))
    for p in sorted({J[-1] for J,H in allcases}):
        cases=[(J,H) for J,H in allcases if J[-1]==p]
        counts=Counter()
        minbase=minpos=maxpos=None
        neg_example=None
        for batch in range(0,len(cases),8):
            part=cases[batch:batch+8]
            inp="".join(" ".join(map(str,(s,)+J+H))+"\n" for J,H in part)
            rows=subprocess.check_output([str(exe)],input=inp,text=True).splitlines()
            assert len(rows)==len(part)
            for (J,H),row in zip(part,rows):
                pos,neg,base,check,lo,hi,q,cv=map(int,row.split())
                assert check==scalar(J,H,[1+i%3 for i in range(p)])
                if batch==0:
                    assert base==scalar(J,H,[0]*p)
                counts.update(chambers=1,positive=pos,negative=neg,
                              zero=comb(10+s+p,p)-pos-neg)
                minbase=min(base,minbase) if minbase is not None else base
                minpos=min(lo,minpos) if minpos is not None else lo
                maxpos=max(hi,maxpos) if maxpos is not None else hi
                if neg and neg_example is None:
                    neg_example=(J,H,tuple((q>>(4*i))&15 for i in range(p)),cv)
            if time.monotonic()-start>235:
                print("TIME checkpoint:",s,p,batch+len(part),"of",len(cases),
                      dict(counts),minbase,minpos,maxpos,neg_example,flush=True)
                raise SystemExit
        print("marks,gaps",s,p,dict(counts),"min base, positive range",minbase,minpos,maxpos,
              "negative example",neg_example,"seconds",round(time.monotonic()-start,1),flush=True)
```
