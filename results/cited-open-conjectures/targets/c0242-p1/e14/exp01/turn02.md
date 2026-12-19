```python
from pathlib import Path
from tempfile import mkdtemp
import subprocess, sys

work = Path(mkdtemp(prefix="degree8201-"))
src = work / "join.cpp"
src.write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using U = uint32_t;
using Word = vector<int>; // actual occupied indices, not unoriented pair indices
constexpr int n=8201;
int p;
struct V { int a=0,b=0; };
int red(int a){return a>=p ? a-p : a;}
V add(V x,V y){return {red(x.a+y.a),red(x.b+y.b)};}
V sub(V x,V y){return {red(x.a+p-y.a),red(x.b+p-y.b)};}
U key(V x){return U(x.a*p+x.b);}
int pop(U x){return __builtin_popcount(x);}
int bit(U x){return __builtin_ctz(x);}
bool prime(int x){for(int j=2;j*j<=x;++j) if(x%j==0)return false;return true;}

struct Entry {V v; U supp,plus;};
vector<Entry> halfwords(const vector<V>& w,int start,int len){
    vector<Entry> a(1,Entry{{0,0},0,0});
    for(int j=0;j<len;++j){
        int m=a.size(); a.resize(3*m);
        for(int i=0;i<m;++i){
            auto e=a[i]; U s=e.supp|(1u<<j);
            a[m+i]={sub(e.v,w[start+j]),s,e.plus};
            a[2*m+i]={add(e.v,w[start+j]),s,e.plus|(1u<<j)};
        }
    }
    return a;
}

// Right half: exact two-residue lookup. A packed entry keeps the high
// residue-key bits as well as a unique ternary-word index; no hash-only hits.
struct Table {
    vector<Entry> lo,hi;
    vector<U> pos,data;
    int nl,h,b; U mask,rankmask;
    void build(const vector<V>& w,int start,int len){
        nl=len/2;
        lo=halfwords(w,start,nl); hi=halfwords(w,start+nl,len-nl);
        U total=lo.size()*hi.size();
        b=0; while((1u<<b)<total)++b;
        h=min(22,b); mask=(1u<<h)-1; rankmask=(1u<<b)-1;
        assert((uint64_t((U(p*p-1)>>h))<<b)<(uint64_t(1)<<32));
        pos.assign(mask+2,0); data.resize(total);
        for(auto e:hi)for(auto f:lo)++pos[key(add(e.v,f.v))&mask];
        U sum=0;
        for(U j=0;j<=mask;++j){sum+=pos[j];pos[j]=sum;}
        pos[mask+1]=sum; assert(sum==total);
        U rank=0;
        for(auto e:hi)for(auto f:lo){
            U k=key(add(e.v,f.v));
            data[--pos[k&mask]]=((k>>h)<<b)|rank++;
        }
    }
    template<class Fn> inline void hits(V target,Fn&& fn) const {
        U k=key(target),i=k&mask,high=k>>h,L=lo.size();
        for(U j=pos[i];j<pos[i+1];++j){
            U e=data[j]; if((e>>b)!=high)continue;
            U rank=e&rankmask; const auto &x=lo[rank%L], &y=hi[rank/L];
            fn(x.supp|(y.supp<<nl),x.plus|(y.plus<<nl));
        }
    }
};
bool has(const Word& w,int k){return find(w.begin(),w.end(),k)!=w.end();}
bool stride(const Word& w,int old,int d){
    for(int j=0;j<=4;++j)for(int h=0;h<3;++h){
        int a=911*j+h,b=911*j+2-h;
        if(max(a,b)>old && max(a,b)<=d && has(w,a)!=has(w,n-b))return false;
    }
    return true;
}
Word extend(const Word& w,int start,U left,U right){
    Word out=w;
    for(;left;left&=left-1)out.push_back(start+bit(left));
    for(;right;right&=right-1)out.push_back(n-start-bit(right));
    return out;
}
struct Match {U plus;int next;};
vector<Word> step(const vector<Word>& in,int old,int d){
    int g=d-old, start=old+1, r=min(15,g/2), l=g-r;
    assert(g>0 && g<=32 && l<=17);
    U AL=(1u<<l)-1, AR=(1u<<r)-1;
    array<vector<V>,2> w,sum,dbl;
    for(auto& a:w)a.resize(d+1);
    vector<int> inv(d+1);inv[1]=1;
    for(int j=2;j<=d;++j)inv[j]=p-(p/j)*inv[p%j]%p;
    int c=1;
    for(int k=0;k<=d;++k){
        int x=(d-2*k+p)%p,x2=x*x%p,v=c*x%p;
        w[0][k]={c,c*x2%p};         // Y: moments 0,2
        w[1][k]={v,v*x2%p};         // X: moments 1,3
        if(k<d)c=(p-c)*(d-k)%p*inv[k+1]%p;
    }
    V shift{};
    for(int k=start;k<=d;++k)shift=add(shift,w[1][k]);
    array<Table,2> tab;
    for(int t=0;t<2;++t){
        tab[t].build(w[t],start+l,r);
        sum[t].resize(AL+1);dbl[t].resize(AL+1);
        for(U m=1;m<=AL;++m){
            V z=add(sum[t][m&(m-1)],w[t][start+bit(m)]);
            sum[t][m]=z;dbl[t][m]=add(z,z);
        }
    }
    auto residual=[&](const Word& P){
        array<V,2> t{};
        for(int i:P){
            int k=min(i,n-i);
            t[0]=(i==k)?sub(t[0],w[0][k]):add(t[0],w[0][k]);
            t[1]=sub(t[1],w[1][k]);
        }
        return t;
    };
    vector<Word> out;
    vector<int> head(AR+1,-1);vector<U> touched;vector<Match> matches;
    for(const Word& P:in){
        auto need=residual(P);
        need[1]=sub(need[1],shift);  // H=X+1 on all new pairs
        auto enumpar=[&](int t,U s,auto&& fn){
            V base=add(need[t],sum[t][s]);
            for(U plus=s;;plus=(plus-1)&s){
                tab[t].hits(sub(base,dbl[t][plus]),[&](U rs,U rp){
                    fn(rs,plus|(rp<<l));
                });
                if(!plus)break;
            }
        };
        size_t before=out.size();
        for(U A=0;A<=AL;++A){      // support of Y on left half of this gap
            int t=(2*pop(A)>l);
            U s=t?(AL^A):A;
            matches.clear();touched.clear();
            enumpar(t,s,[&](U B,U plus){
                if(head[B]<0)touched.push_back(B);
                int ix=matches.size();matches.push_back({plus,head[B]});head[B]=ix;
            });
            if(!matches.empty())enumpar(1-t,AL^s,[&](U B,U plus){
                U C=AR^B;           // complementary supports on the right half
                U ys=A|((t?B:C)<<l);
                for(int j=head[C];j>=0;j=matches[j].next){
                    U yp=t?plus:matches[j].plus,xp=t?matches[j].plus:plus;
                    Word Q=extend(P,start,xp|yp,xp|(ys^yp));
                    if(stride(Q,old,d)){
                        auto m=residual(Q);
                        assert(key(m[0])==0 && key(m[1])==0);
                        out.push_back(move(Q));
                    }
                }
            });
            for(U B:touched)head[B]=-1;
        }
        if(g<=4 && in.size()<=16){
            size_t brute=0;
            for(U a=0;a<(1u<<g);++a)for(U b=0;b<(1u<<g);++b){
                Word Q=extend(P,start,a,b);auto m=residual(Q);
                brute+=(key(m[0])==0 && key(m[1])==0 && stride(Q,old,d));
            }
            assert(out.size()-before==brute);
        }
    }
    return out;
}
int main(int argc,char** argv){
    using clock=chrono::steady_clock;auto begin=clock::now();
    int old=10,peak=0;vector<Word> front;
    ifstream ck(argv[1]);
    if(ck){
        size_t m;ck>>old>>peak>>m;
        while(m--){int z;ck>>z;Word w(z);for(int& i:w)ck>>i;front.push_back(move(w));}
        assert(ck);ck.close();
    }else{
        for(U abc: {0u,3u,5u,6u}){
            Word w;for(int j=0;j<3;++j)if(abc>>j&1){
                w.push_back(4+j);w.push_back(8191+4+j);
            }
            front.push_back(move(w));
        }
        peak=4;
    }
    for(p=n-old-1;p>n/2;--p)if(prime(p)){
        int d=n-p,g=d-old;
        if(g>=28)cout<<"start "<<p<<" gap "<<g<<" parents "<<front.size()<<endl;
        auto next=step(front,old,d);
        peak=max(peak,int(next.size()));
        if(g>=24 || next.size()>10 || (front.size()>1 && next.size()<=1) || p==4111){
            array<int,8> seeds{};
            for(auto& w:next)++seeds[4*has(w,4)+2*has(w,5)+has(w,6)];
            cout<<"p "<<p<<" d "<<d<<" seeds(000,011,101,110) "
                <<seeds[0]<<" "<<seeds[3]<<" "<<seeds[5]<<" "<<seeds[6]<<endl;
        }
        old=d;front=move(next);assert(!front.empty());
        if(chrono::duration<double>(clock::now()-begin).count()>195 && p!=4111){
            ofstream f(argv[1]);f<<old<<" "<<peak<<" "<<front.size()<<"\n";
            for(const auto& w:front){f<<w.size();for(int i:w)f<<" "<<i;f<<"\n";}
            f.close();assert(f);
            cout<<"PAUSED "<<p<<" "<<front.size()<<" peak "<<peak<<endl;return 0;
        }
    }
    assert(old==4090);
    cout<<"FINAL "<<front.size()<<" peak "<<peak<<"\n";
    for(auto& w:front){cout<<"PREFIX";for(int i:w)cout<<" "<<i;cout<<"\n";}
}
''')
subprocess.run(["g++","-O3","-std=c++17",str(src),"-o",str(work/"join")],check=True)
driver = work / "finish.py"
driver.write_text(r'''
from pathlib import Path
import subprocess, sys
from math import comb
from collections import Counter
work=Path(__file__).resolve().parent
child=subprocess.Popen([str(work/"join"),str(work/"checkpoint")],
                       stdout=subprocess.PIPE,text=True)
prefixes=[]; expected=None
for line in child.stdout:
    print(line,end="",flush=True)
    s=line.split()
    if s and s[0]=="FINAL":expected=int(s[1])
    if s and s[0]=="PREFIX":prefixes.append(list(map(int,s[1:])))
assert child.wait()==0
if expected is not None:
    assert expected==len(prefixes)
    n,N=8201,8198
    coeff=[1]
    for j in range(N):coeff.append(-coeff[-1]*(N-j)//(j+1))
    def row(k):return [coeff[k-h] if 0<=k-h<=N else 0 for h in range(4)]
    free=list(range(4091,4099))+list(range(4103,4111))
    assert {min(i,n-i) for i in free}==set(range(4091,4099))
    cols=list(map(row,free));passed=Counter();count=0;witnesses=0
    for fixed in prefixes:
        assert all(min(i,n-i)<=4090 for i in fixed)
        v=[sum(row(i)[h] for i in fixed) for h in range(4)]
        gray=0
        for j in range(1<<len(free)):
            if j:
                b=(j&-j).bit_length()-1;gray^=1<<b
                sign=1 if gray>>b&1 else -1
                for h in range(4):v[h]+=sign*cols[b][h]
            count+=1
            for h in range(4):
                if v[h]:break
                passed[h]+=1
            else:
                supp=sorted(fixed+[i for b,i in enumerate(free) if gray>>b&1])
                direct=[sum((-1)**(i-h)*comb(N,i-h) for i in supp if 0<=i-h<=N)
                        for h in range(4)]
                assert direct==v
                print("EXACT SUPPORT",supp,"WINDOWS",direct,flush=True)
                witnesses+=bool(supp)
    print("completions, successive window survivor counts, nonconstant witnesses:",
          count,[passed[i] for i in range(4)],witnesses,flush=True)
''')
print("work:",work, "resume:",sys.executable,driver,flush=True)
subprocess.run([sys.executable,str(driver)],check=True)
```
