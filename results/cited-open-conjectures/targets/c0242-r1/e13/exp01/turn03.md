```python
from pathlib import Path
from tempfile import mkdtemp
from subprocess import run, TimeoutExpired
from time import monotonic
from fractions import Fraction

work = Path(mkdtemp(prefix="row8266-join-", dir=".")).resolve()
print("Private checkpoint directory:", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U = uint64_t;
using I = uint32_t;
using Known = bitset<8300>;
using Word = vector<int>; // support among assigned indices
const U REP = 0x0001000100010001ULL, TOP = REP << 15, EMPTY = ~U(0);
int n, p;
U bias;
inline U add4(U x,U y) {
    U z=x+y;
    return z-(((z+bias)&TOP)>>15)*p;
}
inline U neg4(U x) {
    U y=0;
    for(int s=0;s<4;s++) {
        int t=(x>>(16*s))&65535;
        if(t) y |= U(p-t)<<(16*s);
    }
    return y;
}
bool prime(int x) {
    for(int i=2;i*i<=x;i++) if(x%i==0) return false;
    return x>=2;
}
struct Constraint { vector<int> idx,good; };
vector<Constraint> constraints;
void make_constraints() {
    for(auto hp : {pair<int,int>{8,1033},{2,4133}}) {
        auto [h,q]=hp;
        assert(prime(q) && h*q>=n-3 && h*q<=n);
        for(int s=0;s+h*q<=n;s++) {
            Constraint c;
            for(int j=0;j<=h;j++) c.idx.push_back(s+j*q);
            for(int w=0;w<(1<<(h+1));w++) {
                int z=0, b=1;
                for(int j=0;j<=h;j++) {
                    if(w>>j&1) z+=(j%2?-b:b);
                    b=b*(h-j)/(j+1);
                }
                if(z%q==0) c.good.push_back(w);
            }
            constraints.push_back(c);
        }
    }
}
struct Hash {
    vector<U> key;
    vector<I> id;
    size_t mask;
    int shift;
    explicit Hash(uint64_t count) {
        size_t m=2; int lg=1;
        while(m<count+count/2+2) {m*=2;lg++;}
        mask=m-1;shift=64-lg;
        key.assign(m,EMPTY); id.resize(m);
    }
    inline size_t slot(U z) const {
        z^=z>>27; z*=0x9e3779b97f4a7c15ULL;
        return z>>shift;
    }
    inline void insert(U z,I m) {
        size_t i=slot(z);
        while(key[i]!=EMPTY) i=(i+1)&mask;
        key[i]=z;id[i]=m;
    }
    template<class Fn> inline void matches(U z,Fn f) const {
        size_t i=slot(z);
        while(key[i]!=EMPTY) {
            if(key[i]==z) f(id[i]);
            i=(i+1)&mask;
        }
    }
};
vector<U> table(const vector<U>& cs,int lo,int hi,bool negative) {
    vector<U> t(size_t(1)<<(hi-lo));
    for(int j=lo;j<hi;j++) {
        size_t b=size_t(1)<<(j-lo);
        U v=negative?neg4(cs[j]):cs[j];
        for(size_t i=0;i<b;i++) t[b+i]=add4(t[i],v);
    }
    return t;
}
struct Entry { U key; I mask; };
struct Group {
    vector<int> at;
    vector<Entry> e;
    Group(const vector<U>& t,int maskshift):at(p+1),e(t.size()) {
        for(U x:t) ++at[(x&65535)+1];
        for(int i=0;i<p;i++) at[i+1]+=at[i];
        auto pos=at;
        for(I i=0;i<t.size();i++) e[pos[t[i]&65535]++]={t[i],i<<maskshift};
    }
};
template<class Fn> inline void pairs(const Group& a,const Group& b,int residue,Fn f) {
    int v=residue;
    for(int u=0;u<p;u++) {
        for(int i=a.at[u];i<a.at[u+1];i++) {
            const Entry x=a.e[i];
            for(int j=b.at[v];j<b.at[v+1];j++) {
                const Entry y=b.e[j];
                f(add4(x.key,y.key),x.mask|y.mask);
            }
        }
        if(--v<0) v=p-1;
    }
}
vector<Word> join(const Known& A,const Known& K,const vector<Word>& pp,uint64_t& raw) {
    raw=0; bias=U(32768-p)*REP;
    if((A&~K).none() && pp.size()==1 && pp[0].empty()) {raw=1;return pp;}
    int a=(n-3)/p,r=(n-3)%p;
    vector<int> c(r+1), inv(r+2);
    c[0]=1; inv[1]=1;
    for(int j=1;j<=r;j++) {
        if(j>1) inv[j]=int(1LL*(p-p/j)*inv[p%j]%p);
        c[j]=int(-1LL*c[j-1]*(r-j+1)*inv[j]%p+p)%p;
    }
    vector<U> col(n+1),cs;
    vector<int> idx;
    for(int k=0;k<=n;k++) if(A[k]) {
        int h=k/p,t=k%p;
        assert(h<=a && t<=r+3);
        int f=(h==1?-a:1);
        for(int s=0;s<4;s++) if(t>=s && t-s<=r)
            col[k]|=U((f*c[t-s]%p+p)%p)<<(16*s);
        if(!K[k]) {cs.push_back(col[k]);idx.push_back(k);}
    }
    int d=idx.size(), l=d/2;
    assert(d<=60);
    vector<U> offset(pp.size());
    for(size_t g=0;g<pp.size();g++) {
        U v=0;
        for(int k:pp[g]) v=add4(v,col[k]);
        offset[g]=neg4(v);
    }
    Known K2=K|A;
    vector<Word> out;
    auto accept=[&](size_t g,I lm,I rm) {
        ++raw;
        U m=U(lm)|(U(rm)<<l);
        Word w=pp[g];
        while(m) {w.push_back(idx[__builtin_ctzll(m)]);m&=m-1;}
        Known x;
        U check=0;
        for(int k:w) {assert(K2[k] && !x[k]);x.set(k);check=add4(check,col[k]);}
        assert(check==0);
        for(auto& c:constraints) {
            int v=0,b=0;
            for(int j=0;j<int(c.idx.size());j++) {
                b|=int(K2[c.idx[j]])<<j;
                v|=int(x[c.idx[j]])<<j;
            }
            bool ok=false;
            for(int z:c.good) if((z&b)==v) {ok=true;break;}
            if(!ok) return;
        }
        out.push_back(move(w));
    };
    if(d<=38) {
        auto left=table(cs,0,l,false), right=table(cs,l,d,true);
        Hash H(left.size());
        for(I i=0;i<left.size();i++) H.insert(left[i],i);
        for(size_t g=0;g<pp.size();g++) for(I j=0;j<right.size();j++) {
            U target=add4(offset[g],right[j]);
            H.matches(target,[&](I i){accept(g,i,j);});
        }
    } else {
        int h=l/2,b=(d-l)/2;
        Group X(table(cs,0,h,false),0),Y(table(cs,h,l,false),h);
        Group V(table(cs,l,l+b,true),0),W(table(cs,l+b,d,true),b);
        uint64_t mx=0;
        for(int k=0;k<p;k++) {
            uint64_t count=0; int v=k;
            for(int u=0;u<p;u++) {
                count+=uint64_t(X.at[u+1]-X.at[u])*(Y.at[v+1]-Y.at[v]);
                if(--v<0) v=p-1;
            }
            mx=max(mx,count);
        }
        Hash H(mx);
        for(int k=0;k<p;k++) {
            fill(H.key.begin(),H.key.end(),EMPTY);
            pairs(X,Y,k,[&](U z,I i){H.insert(z,i);});
            for(size_t g=0;g<pp.size();g++) {
                int t=k-int(offset[g]&65535);
                if(t<0) t+=p;
                if(offset[g]==0)
                    pairs(V,W,t,[&](U z,I j){H.matches(z,[&](I i){accept(g,i,j);});});
                else
                    pairs(V,W,t,[&](U z,I j){H.matches(add4(z,offset[g]),[&](I i){accept(g,i,j);});});
            }
        }
    }
    return out;
}
struct Step {int p; Known A;};
int main(int argc,char** argv) {
    assert(argc==3);
    n=stoi(argv[1]); int stop=stoi(argv[2]);
    assert(n==8266 || n==8267);
    make_constraints();
    Known K;
    for(int k=0;k<=n;k++) if(k<=n-8147 || k>=8147 || (k>=4111 && k<=n-4111)) K.set(k);
    vector<Step> todo;
    for(int q=8146;q>3000;q--) if(prime(q) && q!=4129 && q!=4127 && q!=4111) {
        int a=(n-3)/q,r=(n-3)%q;
        if((a!=1 && a!=2) || r+3>=q) continue;
        Known A;
        for(int i=0;i<=a;i++) for(int t=0;t<=r+3;t++) A.set(i*q+t);
        todo.push_back({q,A});
    }
    string state="row"+to_string(n)+".state";
    vector<Word> pp(1);
    int last=0;
    ifstream in(state);
    if(in) {
        size_t count;
        in>>last>>count; pp.resize(count);
        for(auto& w:pp) {size_t t;in>>t;w.resize(t);for(int& k:w) in>>k;}
        assert(in); in.close();
    }
    bool live=(last==0),closure=false;
    if(pp.empty() || (last!=0 && last==stop)) {
        cout<<n<<" already at "<<last<<" branches "<<pp.size()<<endl;return 0;
    }
    while(!todo.empty()) {
        size_t best=0, bestd=10000;
        for(size_t j=0;j<todo.size();j++) {
            size_t d=(todo[j].A&~K).count();
            if(d<bestd) {best=j;bestd=d;}
        }
        auto step=todo[best];todo.erase(todo.begin()+best);
        p=step.p; if(p==3137) closure=true;
        if(!live) {K|=step.A;if(p==last) live=true;continue;}
        auto t0=chrono::steady_clock::now();
        auto prev=pp.size();
        uint64_t raw;
        auto out=join(step.A,K,pp,raw);
        K|=step.A;
        size_t filtered=out.size(), closed=0;
        if(closure) {
            for(int k=3137;k<=n-3137;k++) assert(K[k]);
            auto it=remove_if(out.begin(),out.end(),[&](const Word& w) {
                int v=0;
                for(int k:w) if(k>=3137 && k<=n-3137) ++v;
                return v==0 || v==n-2*3137+1;
            });
            closed=out.end()-it;out.erase(it,out.end());
        } else {
            assert(any_of(out.begin(),out.end(),[](auto& w){return w.empty();}));
        }
        pp=move(out);
        ofstream st(state+".new");st<<p<<" "<<pp.size()<<"\n";
        for(auto& w:pp) {st<<w.size();for(int k:w) st<<" "<<k;st<<"\n";}
        st.close();assert(st && rename((state+".new").c_str(),state.c_str())==0);
        if(bestd>=38 || raw!=1 || prev!=1 || closed || p==stop || p==3121) {
            auto ms=chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now()-t0).count();
            cout<<n<<" p="<<p<<" free="<<bestd<<" parents="<<prev<<" mod="<<raw
                <<" spaced="<<filtered<<" closed="<<closed<<" remain="<<pp.size()<<" ms="<<ms<<endl;
        }
        if(p==stop || pp.empty()) return 0;
    }
    return 0;
}
'''
run(["g++", "-std=c++17", "-O3", "-march=native", "-x", "c++", "-", "-o", str(work/"solver")],
    input=src, text=True, check=True)
for N in (8255,8265,8267):
    q = Fraction(3136,N-3136+1)
    B = q/(1-q*q) + 2*q*(1+q*q)/((N-6272)*(1-q*q)**2)
    assert B < 1
    print("B",N,3136,B,flush=True)

deadline = monotonic()+265
for n in (8266,8267):
    try:
        run([str(work/"solver"),str(n),"7759"],cwd=work,check=True,
            timeout=max(1,deadline-monotonic()))
    except TimeoutExpired:
        print(n,"time limit; last completed prime is checkpointed",flush=True)
        break
for state in sorted(work.glob("*.state")):
    with state.open() as f:
        print(state.name,"last prime and remaining branches:",f.readline().strip(),flush=True)
```
