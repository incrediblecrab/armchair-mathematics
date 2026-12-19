```python
from pathlib import Path
import subprocess, shutil

base = Path("/tmp/dd-primitive-7solt5pm")
src = r'''
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using U = uint64_t;
struct Key {
    int k,a,b;
    bool operator==(const Key& x)const{return k==x.k&&a==x.a&&b==x.b;}
};
struct Hash {
    size_t operator()(const Key& x)const{
        U h=(U(x.a)*0x9e3779b185ebca87ULL)^(U(x.b)*0xc2b2ae3d27d4eb4fULL)^x.k;
        return h^(h>>30);
    }
};
struct DD {
    int n,m;
    vector<Key> nodes;
    unordered_map<Key,int,Hash> uniq;
    unordered_map<U,int> cache;
    DD(int n_,int m_):n(n_),m(m_),nodes{{n,0,0}}{}
    int lev(int v){return nodes[v>>1].k;}
    int child(int v,int d){auto a=nodes[v>>1];return (d?a.b:a.a)^(v&1);}
    int mk(int k,int a,int b){
        if(a==b)return a;
        int c=a&1; Key key{k,a^c,b^c};
        auto it=uniq.find(key);
        if(it!=uniq.end())return it->second^c;
        int id=2*int(nodes.size());nodes.push_back(key);uniq.emplace(key,id);return id^c;
    }
    int meet(int a,int b){
        if(a<2)return a?b:0;
        if(b<2)return b?a:0;
        if(a==b)return a;
        if((a^b)==1)return 0;
        if(a>b)swap(a,b);
        U key=(U(a)<<32)|U(b);
        auto it=cache.find(key);if(it!=cache.end())return it->second;
        int k=min(lev(a),lev(b));
        int lo=meet(lev(a)==k?child(a,0):a,lev(b)==k?child(b,0):b);
        int hi=meet(lev(a)==k?child(a,1):a,lev(b)==k?child(b,1):b);
        int v=mk(k,lo,hi);cache.emplace(key,v);return v;
    }
    int choose(int k,int a,int b){
        if(a==b)return a;
        if(k<min(lev(a),lev(b)))return mk(k,a,b);
        int h=mk(k,0,1);
        return 1^meet(1^meet(h^1,a),1^meet(h,b));
    }
    // Rank digits of rotation j are B[(j+k)%n] xor B[j-1]
    // xor (B[n-1] if j+k >= n else 0).
    int cmp(int j,int k,int u,int v,U known,U ones){
        if(k==n)return 0;
        int l=(j+k)%n, inv=u^(j+k>=n?v:0);
        U K=U(1)<<k,L=U(1)<<l;
        int outer[2]={0,0};
        for(int a=0;a<2;a++){
            if((known&K)&&a!=bool(ones&K))continue;
            int inner[2]={0,0};
            for(int b=0;b<2;b++){
                if((known&L)&&b!=bool(ones&L))continue;
                inner[b]=(a!=(b^inv)) ? a :
                    cmp(j,k+1,u,v,known|K|L,ones|(a?K:0)|(b?L:0));
            }
            outer[a]=(known&L)?inner[bool(ones&L)]:choose(l,inner[0],inner[1]);
        }
        return (known&K)?outer[bool(ones&K)]:choose(k,outer[0],outer[1]);
    }
    int guard(int j,int step,U known,U ones){
        if(step==2)return cmp(j,0,bool(ones&(U(1)<<(j-1))),
                              bool(ones&(U(1)<<(n-1))),known,ones);
        int k=step?n-1:j-1; U b=U(1)<<k;
        if(known&b)return guard(j,step+1,known,ones);
        int lo=guard(j,step+1,known|b,ones);
        int hi=guard(j,step+1,known|b,ones|b);
        return choose(k,lo,hi);
    }
    int canonical(unsigned p){
        U known=(U(1)<<m)-1,ones=0;
        for(int i=0;i<m;i++)if((p>>(m-1-i))&1)ones|=U(1)<<i;
        int root=choose(n-2,mk(n-1,0,1),mk(n-1,1,0));
        for(int j=1;j<n&&root;j++)root=meet(root,1^guard(j,0,known,ones));
        return root;
    }
    struct S{U count,first,last;bool bad;};
    unordered_map<U,S> sums;
    int next(int a,int k,int b){return lev(a)==k?child(a,b):a;}
    static bool badstep(U r,U s){U d=r^s;return __builtin_popcountll(d^(d>>1))!=1;}
    S summ(int a,int k){
        if(a==0)return {0,0,0,false};
        if(k==n)return {1,0,0,false};
        U key=(U(a)<<6)|U(k);
        auto it=sums.find(key);if(it!=sums.end())return it->second;
        U bit=U(1)<<(n-1-k);
        S l=summ(next(a,k,0),k+1), h=summ(next(a,k,1),k+1);
        h.first|=bit;h.last|=bit;
        S out={l.count+h.count,l.count?l.first:h.first,h.count?h.last:l.last,
               l.bad||h.bad||(l.count&&h.count&&badstep(l.last,h.first))};
        sums.emplace(key,out);return out;
    }
    template<class F> void exceptions(int a,int k,U pref,F &visit){
        if(!summ(a,k).bad)return;
        U bit=U(1)<<(n-1-k);
        int l=next(a,k,0),h=next(a,k,1);
        S ls=summ(l,k+1),hs=summ(h,k+1);
        exceptions(l,k+1,pref,visit);
        if(ls.count&&hs.count&&badstep(ls.last,bit|hs.first))
            visit(pref|ls.last,pref|bit|hs.first);
        exceptions(h,k+1,pref|bit,visit);
    }
};
bool possible(unsigned p,int m){
    if(p>>(m-1))return false;
    for(int j=1;j<m;j++){
        unsigned mask=(1u<<(m-j))-1;
        unsigned inv=(p>>(m-j))&1;
        if(((p&mask)^(inv?mask:0))<(p>>j))return false;
    }
    return true;
}
int main(int argc,char**argv){
    int n=atoi(argv[1]),m=atoi(argv[2]),begin=atoi(argv[3]),end=atoi(argv[4]);
    bool dump=argc>5;
    U total=0,groups=0,nodes=0,first=0,last=0,nonunit=0,prim=0,fail=0;
    U mask=(U(1)<<n)-1;
    auto visit=[&](U r,U s){
        nonunit++;
        U x=r^(r>>1), z=s^(s>>1),y=x;
        int d=n,period=n;
        for(int j=0;j<n;j++){
            d=min(d,__builtin_popcountll(y^z));
            y=((y<<1)&mask)|(y>>(n-1));
            if(y==x){period=j+1;break;}
        }
        if(period==n){
            prim++;
            if(d!=1){fail++;if(fail<=10)cout<<"WITNESS "<<n<<" "<<r<<" "<<s<<" "<<d<<endl;}
        }
    };
    auto start=chrono::steady_clock::now();
    for(int p=begin;p<end;p++){
        if(!possible(p,m))continue;
        DD f(n,m);
        int a=f.canonical(p); auto ss=f.summ(a,m);
        if(!ss.count)continue;
        U pref=U(p)<<(n-m),lo=pref|ss.first,hi=pref|ss.last;
        if(total&&DD::badstep(last,lo))visit(last,lo);
        if(!total)first=lo;
        if(dump){
            auto rec=[&](auto&&self,int a,int k,U v)->void{
                if(!a)return;
                if(k==n){cout<<"rank "<<v<<"\n";return;}
                self(self,f.next(a,k,0),k+1,v);
                self(self,f.next(a,k,1),k+1,v|(U(1)<<(n-1-k)));
            };rec(rec,a,m,pref);
        }
        f.exceptions(a,m,pref,visit);
        last=hi;total+=ss.count;groups++;nodes+=f.nodes.size();
    }
    cout<<"RESULT "<<n<<" "<<m<<" "<<begin<<" "<<end<<" "<<groups<<" "<<total
        <<" "<<first<<" "<<last<<" "<<nonunit<<" "<<prim<<" "<<fail<<" "<<nodes
        <<" "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
'''
cpp = base/"rankdd.cpp"
exe = base/"rankdd"
cpp.write_text(src)
cc = shutil.which("g++") or shutil.which("clang++")
assert cc, "no C++ compiler"
subprocess.run([cc,"-O3","-std=c++17",str(cpp),"-o",str(exe)],check=True)
def invoke(n,m,a,b,dump=False,limit=55):
    args = [str(exe),*map(str,(n,m,a,b))]+(["dump"] if dump else [])
    return subprocess.check_output(args,timeout=limit,text=True).splitlines()
import sys
sys.path.insert(0,str(base))
from ddsat import C,gray
for n in (9,12,15):
    m=5
    lines=invoke(n,m,0,1<<(m-1),True)
    result=[int(x.split()[1]) for x in lines if x.startswith("rank ")]
    direct=[r for r in range(1,1<<(n-1)) if C(gray(r),n)==r]
    assert result==direct
    print(lines[-1],flush=True)
for args in [(25,9,0,256),(38,13,300,340),(40,13,400,440),(41,13,600,640)]:
    try: print(invoke(*args,limit=68)[-1],flush=True)
    except subprocess.TimeoutExpired: print("range timeout",args,flush=True)
```
