```python
# Exhaust the finite residue without spectral, degree-profile, or core pruning.
# Generate disconnected parents too: deleting a minimum-degree vertex need
# not preserve connectivity. Check every level against independent Burnside counts.
from collections import Counter
from fractions import Fraction
from math import factorial, lcm
from pathlib import Path
import subprocess, tempfile

source = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std;
using boost::multiprecision::cpp_int;
using U = uint64_t;
using Rows = array<int,10>;
struct Part { array<int,10> cell{}; int size=0; };
int pc(int x){return __builtin_popcount((unsigned)x);}
int first(int x){return __builtin_ctz((unsigned)x);}

Part refine(const Rows& a, Part p){
    while(true){
        Part s;
        for(int i=0;i<p.size;++i){
            int c=p.cell[i];
            if(!(c&(c-1))){s.cell[s.size++]=c;continue;}
            array<pair<U,int>,10> z; int k=0;
            for(int w=c;w;w&=w-1){
                int v=first(w); U sig=0;
                for(int h=0;h<p.size;++h) sig=(sig<<4)+pc(a[v]&p.cell[h]);
                z[k++]={sig,1<<v};
            }
            sort(z.begin(),z.begin()+k);
            for(int h=0;h<k;++h){
                if(h==0||z[h].first!=z[h-1].first)s.cell[s.size++]=0;
                s.cell[s.size-1]|=z[h].second;
            }
        }
        if(s.size==p.size)return s;
        p=s;
    }
}
U canon(const Rows& a, Part p, int n){
    if(p.size==n){
        U code=0; int k=0;
        for(int j=1;j<n;++j){
            int row=a[first(p.cell[j])];
            for(int i=0;i<j;++i,++k)if(row&p.cell[i])code|=U(1)<<k;
        }
        return code;
    }
    int g=-1;
    for(int i=0;i<p.size;++i)
        if(pc(p.cell[i])>1 && (g<0||pc(p.cell[i])<pc(p.cell[g])))g=i;
    int tried=0; U best=~U(0);
    for(int w=p.cell[g];w;w&=w-1){
        int v=first(w),bit=1<<v; bool twin=false;
        for(int h=tried;h;h&=h-1){
            int u=first(h);
            if(!((a[v]^a[u])&~(bit|(1<<u)))){twin=true;break;}
        }
        if(twin)continue;
        tried|=bit; Part q;
        for(int i=0;i<p.size;++i){
            if(i==g){q.cell[q.size++]=bit;q.cell[q.size++]=p.cell[i]^bit;}
            else q.cell[q.size++]=p.cell[i];
        }
        best=min(best,canon(a,refine(a,q),n));
    }
    return best;
}
Rows decode(U code,int n){
    Rows a{};int k=0;
    for(int j=1;j<n;++j)for(int i=0;i<j;++i,++k)
        if((code>>k)&1){a[i]|=1<<j;a[j]|=1<<i;}
    return a;
}
bool connected(const Rows& a,int n){
    int seen=1,work=1;
    while(work){int v=first(work);work&=work-1;int more=a[v]&~seen;seen|=more;work|=more;}
    return seen==(1<<n)-1;
}
int above(const Rows& a,int n,long long q,long long S){
    if(q%S==0)throw logic_error("integral test point");
    // All leading principal minors are nonzero: a nonintegral rational
    // cannot be a root of a monic integral characteristic polynomial.
    cpp_int M[10][10],prev=1;int neg=0;
    for(int i=0;i<n;++i)for(int j=i;j<n;++j)
        M[i][j]=(i==j?q:((a[i]&(1<<j))?-S:0));
    for(int k=0;k<n;++k){
        cpp_int d=M[k][k]; if(d==0)throw logic_error("zero pivot");
        neg+=(d<0)!=(prev<0);
        for(int i=k+1;i<n;++i)for(int j=i;j<n;++j)
            M[i][j]=(M[i][j]*d-M[k][i]*M[k][j])/prev;
        prev=d;
    }
    return neg;
}
struct Weights{
    long long S,lo[82]{},hi[82]{};
    explicit Weights(int bits):S(1LL<<bits){
        for(int k=1;k<=81;++k){
            long long x=0,y=S+1,target=S*S/k;
            while(y-x>1){long long z=(x+y)/2;if(z*z<=target)x=z;else y=z;}
            lo[k]=x;hi[k]=x+(x*x*k!=S*S);
        }
    }
};
int certify(const Rows& a,int n,U code){
    static const Weights tables[]={Weights(8),Weights(16),Weights(30)};
    int degrees[10];for(int i=0;i<n;++i)degrees[i]=pc(a[i]);
    for(int h=0;h<3;++h){
        const auto &w=tables[h];long long l=0,r=0;
        for(int j=1;j<n;++j)for(int set=a[j]&((1<<j)-1);set;set&=set-1){
            int k=degrees[first(set)]*degrees[j];l+=w.lo[k];r+=w.hi[k];
        }
        if(l%w.S==0)--l;
        if(r%w.S==0)++r;
        int lowneg=above(a,n,l-w.S,w.S);
        if(lowneg<=1)return h;
        int highneg=above(a,n,r-w.S,w.S);
        if(highneg>=2||h==2){
            cout<<(highneg>=2?"VIOLATION ":"UNRESOLVED ")<<n<<" "<<code<<" "
                <<l<<" "<<r<<" "<<w.S<<" "<<lowneg<<" "<<highneg<<endl;
            return highneg>=2?3:4;
        }
    }
    throw logic_error("missing outcome");
}
int main(){
    unordered_set<U> prev{0};
    for(int n=2;n<=10;++n){
        unordered_set<U> curr;
        vector<int> masks[11];
        for(int x=0;x<(1<<(n-1));++x)masks[pc(x)].push_back(x);
        for(U code:prev){
            Rows a=decode(code,n-1);int m=__builtin_popcountll(code),b=1<<(n-1);
            int mind=10;for(int i=0;i<n-1;++i)mind=min(mind,pc(a[i]));
            for(int k=0;k<=min({n-1,16-m,mind+1});++k){
                if(n*k>2*(m+k))continue;
                int req=0;
                for(int i=0;i<n-1;++i)if(pc(a[i])<k)req|=1<<i;
                for(int x:masks[k]){
                    if((x&req)!=req)continue;
                    Rows t=a;t[n-1]=x;
                    for(int h=x;h;h&=h-1)t[first(h)]|=b;
                    Part p;p.cell[p.size++]=(1<<n)-1;p=refine(t,p);
                    // The first stable cell is invariant and lies in the
                    // minimum-degree cell. Every graph has a parent obtained
                    // by deleting a vertex of that first cell.
                    if(p.cell[0]&b)curr.insert(canon(t,p,n));
                }
            }
        }
        long long all[17]{},conn[17]{},out[5]{};
        for(U code:curr){
            int m=__builtin_popcountll(code);++all[m];
            Rows a=decode(code,n);if(!connected(a,n))continue;
            ++conn[m];++out[certify(a,n,code)];
        }
        cout<<"N "<<n;
        for(auto v:all)cout<<" "<<v;
        for(auto v:conn)cout<<" "<<v;
        for(auto v:out)cout<<" "<<v;
        cout<<endl;
        prev.swap(curr);
    }
}
'''

def partitions(n, least=1):
    if n == 0:
        yield ()
    for i in range(least, n+1):
        for rest in partitions(n-i, i):
            yield (i,)+rest

def all_unlabelled(n):
    total = [Fraction(0)]*17
    for parts in partitions(n):
        perm = []
        for k in parts:
            b = len(perm)
            perm.extend(b+(j+1)%k for j in range(k))
        unseen = {(i,j) for j in range(n) for i in range(j)}
        f = [1]+[0]*16
        while unseen:
            e = next(iter(unseen))
            k = 0
            while e in unseen:
                unseen.remove(e)
                e = tuple(sorted((perm[e[0]],perm[e[1]])))
                k += 1
            for j in range(16,k-1,-1):
                f[j] += f[j-k]
        centralizer = 1
        for k,v in Counter(parts).items():
            centralizer *= k**v * factorial(v)
        for j in range(17):
            total[j] += Fraction(f[j], centralizer)
    assert all(x.denominator==1 for x in total)
    return list(map(int,total))

# A(x,y) = product_(v,e) (1-x^v y^e)^(-C[v,e]).
# Recover connected counts one vertex order at a time.
from math import comb
A = [all_unlabelled(n) for n in range(11)]
partial = [[0]*17 for _ in range(11)]
partial[0][0] = 1
C = [[0]*17]
for n in range(1,11):
    C.append([a-b for a,b in zip(A[n],partial[n])])
    for m,c in enumerate(C[n]):
        assert c >= 0
        if not c: continue
        for v in range(10,n-1,-1):
            for e in range(17):
                for k in range(1,v//n+1):
                    if k*m>e: break
                    partial[v][e] += partial[v-k*n][e-k*m]*comb(c+k-1,k)
    assert partial[n]==A[n]

with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/"check.cpp").write_text(source)
    subprocess.run(["g++","-std=c++17","-O3",str(p/"check.cpp"),"-o",str(p/"check")],check=True)
    proc=subprocess.Popen([str(p/"check")],stdout=subprocess.PIPE,text=True)
    levels=[]
    for line in proc.stdout:
        if not line.startswith("N "):
            print(line.strip(),flush=True)
            continue
        z=list(map(int,line.split()[1:]))
        n=z[0]; all_counts=z[1:18]; connected_counts=z[18:35]; outcomes=z[35:]
        assert all_counts==A[n] and connected_counts==C[n], (n,all_counts,A[n],connected_counts,C[n])
        assert sum(outcomes)==sum(connected_counts)
        levels.append(n)
        print("n",n,"Burnside and component counts match; connected counts by m=n-1..16:",
              connected_counts[n-1:],"passes at 8,16,30 bits; violations; unresolved:",outcomes,flush=True)
    assert proc.wait()==0 and levels==list(range(2,11))
print("Independent finite enumeration total:",sum(sum(C[n]) for n in range(2,11)))
```
