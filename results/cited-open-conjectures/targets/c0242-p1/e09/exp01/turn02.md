```python
import os
import shutil
import subprocess
import tempfile
from math import comb

# For a gap of width g, group the two ternary tables by their common
# singleton mask on the first l positions. Only one such group needs
# memory at a time. On the other g-l positions use two residue lookups.
src = r'''
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U = uint32_t;
struct P { int a=0,b=0; };
int p;
int mod(int x){ x%=p; return x<0 ? x+p : x; }
int plus1(int a,int b){int x=a+b; return x>=p?x-p:x;}
int minus1(int a,int b){int x=a-b; return x<0?x+p:x;}
P add(P a,P b){return {plus1(a.a,b.a),plus1(a.b,b.b)};}
P sub(P a,P b){return {minus1(a.a,b.a),minus1(a.b,b.b)};}
U key(P x){return U(x.a*p+x.b);}
struct Digit {P v; U one=0,two=0;};
vector<Digit> trits(const vector<P>& w,int lo,int count,int side){
    vector<Digit> v(1);
    for(int j=0;j<count;++j){
        int sz=v.size(); v.resize(3*sz);
        P a=w[lo+j], b=side?sub(P{},a):add(a,a);
        for(int i=0;i<sz;++i){
            auto e=v[i]; U bit=U(1)<<j;
            v[sz+i]={add(e.v,a),e.one|bit,e.two};
            v[2*sz+i]={add(e.v,b),e.one,e.two|bit};
        }
    }
    return v;
}
struct Lookup {
    vector<Digit> a,b;
    vector<U> start,entry;
    int cut,side,shift;
    U low;
    Lookup(const vector<P>& w,int lo,int count,int mode):cut(count/2),side(mode){
        a=trits(w,lo,cut,side);
        b=trits(w,lo+cut,count-cut,side);
        U N=a.size()*b.size(), K=p*p;
        shift=0;
        while((K>>shift)>max(U(1),N/2)) ++shift;
        low=(U(1)<<shift)-1;
        if(uint64_t(N-1)<<shift >= (uint64_t(1)<<32)) abort();
        start.resize(((K-1)>>shift)+2);
        for(auto y:b) for(auto x:a) ++start[(key(add(x.v,y.v))>>shift)+1];
        for(size_t i=1;i<start.size();++i) start[i]+=start[i-1];
        auto next=start; entry.resize(N); U code=0;
        for(auto y:b) for(auto x:a){
            U k=key(add(x.v,y.v));
            entry[next[k>>shift]++]=(code++<<shift)|(k&low);
        }
    }
    template<class Fn> void each(P target,Fn&& fn) const {
        U k=key(target), group=k>>shift, tail=k&low;
        for(U j=start[group];j<start[group+1];++j){
            U e=entry[j];
            if((e&low)!=tail) continue;
            U code=e>>shift, q=code/U(a.size()), r=code-q*U(a.size());
            U one=a[r].one|(b[q].one<<cut), two=a[r].two|(b[q].two<<cut);
            fn(side ? one|two : one, side ? one : two);
        }
    }
};
struct Word {int parent,lo; U left,right;};
struct Hit {U payload; int next;};
bool prime(int q){
    if(q<2) return false;
    for(int t=2;t*t<=q;++t) if(q%t==0) return false;
    return true;
}
int main(int argc,char**argv){
    const int n=8195;
    int seed=argc>1?atoi(argv[1]):8191;
    int prev=n-seed, stages=0;
    vector<Word> words(1);
    vector<int> current{0};
    auto clock0=chrono::steady_clock::now();
    for(p=seed-1;p>=4099;--p){
        if(!prime(p)) continue;
        int d=n-p, lo=prev+1, gap=d-prev, R=min(15,gap/2), L=gap-R;
        if(gap>32 || L>17) abort();
        if(gap>=26)
            cout<<"enter p="<<p<<" gap="<<gap<<" incoming_pairs="<<current.size()<<endl;
        vector<int> inv(d+1);
        inv[1]=1;
        for(int k=2;k<=d;++k) inv[k]=p-(p/k)*inv[p%k]%p;
        vector<P> w[2]; w[0].resize(d+1); w[1].resize(d+1);
        int coeff=1;
        for(int k=0;k<=d;++k){
            int z=mod(n-2*k), z2=z*z%p, odd=coeff*z%p;
            w[0][k]={odd,odd*z2%p};
            w[1][k]={coeff,coeff*z2%p};
            if(k<d) coeff=mod(-(coeff*(d-k)%p)*inv[k+1]);
        }
        Lookup th(w[0],lo+L,R,0),ty(w[1],lo+L,R,1);
        const Lookup* lookup[2]={&th,&ty};
        U lim=U(1)<<L, all=lim-1;
        vector<P> s[2],twice[2];
        for(int side=0;side<2;++side){
            s[side].resize(lim); twice[side].resize(lim);
            for(U m=1;m<lim;++m){
                s[side][m]=add(s[side][m&(m-1)],w[side][lo+__builtin_ctz(m)]);
                twice[side][m]=add(s[side][m],s[side][m]);
            }
        }
        vector<int> following, head(U(1)<<R,-1);
        vector<U> touched;
        vector<Hit> hits;
        for(int parent:current){
            P hist[2]{};
            for(int j=parent;j;j=words[j].parent){
                auto e=words[j];
                for(int right=0;right<2;++right)
                    for(U m=right?e.right:e.left;m;m&=m-1){
                        int k=e.lo+__builtin_ctz(m);
                        hist[0]=add(hist[0],w[0][k]);
                        hist[1]=right?sub(hist[1],w[1][k]):add(hist[1],w[1][k]);
                    }
            }
            // m is H.one == Y.nonzero on the first L positions.
            for(U m=0;m<lim;++m){
                U freebits[2]={all^m,m};
                P target[2]={sub(P{},add(hist[0],s[0][m])),sub(s[1][m],hist[1])};
                int first=(2*__builtin_popcount(m)<L)?1:0;
                for(int pass=0;pass<2;++pass){
                    if(pass && hits.empty()) break;
                    int side=first^pass;
                    U active=freebits[side];
                    for(U t=active;;t=(t-1)&active){
                        lookup[side]->each(sub(target[side],twice[side][t]),
                          [&](U rm,U rv){
                            U v=t|(rv<<L);
                            if(!pass){
                                if(head[rm]<0) touched.push_back(rm);
                                hits.push_back({v,head[rm]});
                                head[rm]=int(hits.size())-1;
                            } else {
                                U single=m|(rm<<L);
                                for(int j=head[rm];j>=0;j=hits[j].next){
                                    U two=side?hits[j].payload:v;
                                    U pos=side?v:hits[j].payload;
                                    U left=two|pos, right=two|(single^pos);
                                    int id=parent;
                                    if(left||right){
                                        id=words.size();
                                        words.push_back({parent,lo,left,right});
                                    }
                                    following.push_back(id);
                                }
                            }
                          });
                        if(!t) break;
                    }
                }
                for(U rm:touched) head[rm]=-1;
                touched.clear(); hits.clear();
            }
        }
        if(count(following.begin(),following.end(),0)!=1) abort();
        if(gap>=22 || current.size()!=1 || following.size()!=1 || !(stages%40) || p==4099)
            cout<<"p="<<p<<" d="<<d<<" gap="<<gap<<" joined_pairs="<<following.size()<<endl;
        current.swap(following); prev=d; ++stages;
        if(p>4099 && current.size()==1 &&
           chrono::duration<double>(chrono::steady_clock::now()-clock0).count()>195){
            cout<<"RESUME "<<p<<endl;
            return 0;
        }
    }
    if(prev!=4096) abort();
    for(int id:current){
        cout<<"FINAL";
        for(int j=id;j;j=words[j].parent){
            auto e=words[j];
            for(U m=e.left;m;m&=m-1) cout<<" "<<e.lo+__builtin_ctz(m);
            for(U m=e.right;m;m&=m-1) cout<<" "<<n-e.lo-__builtin_ctz(m);
        }
        cout<<"\n";
    }
    cout<<"DONE "<<current.size()<<endl;
}
'''
cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
if cc is None:
    print("NO C++ COMPILER")
else:
    path = tempfile.mkdtemp(prefix="odd8195-")
    exe = os.path.join(path, "sieve")
    build = subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                           input=src, text=True, capture_output=True)
    if build.returncode:
        os.rmdir(path)
        raise RuntimeError(build.stderr)
    print("checkpoint executable:", exe, flush=True)
    proc = subprocess.Popen([exe, "8191"], text=True, stdout=subprocess.PIPE)
    n = 8195
    Q = [[], [], [], []]
    w = 1
    for k in range(n+1):
        z = n-2*k
        for r in range(4):
            Q[r].append(w*z**r)
        w = (-w*(n-k))//(k+1)
    final = passed = 0
    done = None
    peak = (0,0)
    nontrivial = 0
    for line in proc.stdout:
        line = line.strip()
        if line.startswith("p="):
            fields = dict(x.split("=") for x in line.split())
            q, count = int(fields["p"]), int(fields["joined_pairs"])
            nontrivial += count > 1
            if count > peak[0]:
                peak = count,q
            print(line, flush=True)
        elif line.startswith("FINAL"):
            weights = list(map(int,line.split()[1:]))
            assert len(weights)==len(set(weights)) and not {4097,4098}.intersection(weights)
            final += 1
            pref = [sum(row[j] for j in weights) for row in Q]
            for left,right in ((0,0),(0,1),(1,0),(1,1)):
                if any(pref[r]+left*Q[r][4097]+right*Q[r][4098] for r in range(4)):
                    continue
                passed += 1
                A = sorted(weights+([4097] if left else [])+([4098] if right else []))
                if A:
                    for m in range(n,-1,-1):
                        D = sum((1 if (m-j)%2==0 else -1)*comb(m,j) for j in A if j<=m)
                        if D:
                            print("NONCONSTANT support, degree, highest difference:",A,m,D,flush=True)
                            break
        elif line.startswith("DONE"):
            done = int(line.split()[1])
        else:
            print(line, flush=True)
    rc = proc.wait()
    print("exit, peak joined pairs and prime, nontrivial stages:",rc,peak,nontrivial)
    if done is not None and rc==0:
        assert done==final
        print("final prefixes, integer center extensions tested, normalized survivors:",
              final,4*final,passed)
        os.unlink(exe)
        os.rmdir(path)
```
