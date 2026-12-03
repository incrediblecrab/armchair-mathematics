```python
import os, shutil, subprocess, tempfile, time
from pathlib import Path

src = r'''
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <map>
#include <memory>
#include <numeric>
#include <vector>
using namespace std;
using Z=mpz_class;
using V=vector<Z>;
using Clock=chrono::steady_clock;
const auto start=Clock::now();
double sec(){return chrono::duration<double>(Clock::now()-start).count();}
void require(bool v,const char *s){if(!v){cerr<<"ERROR "<<s<<endl;exit(3);}}
int ix(int k,int i=0){return k*(k+1)/2+i;}
int L,globalK,firstGroup,lastGroup;
unsigned long C[335][6];
Z binomZ[161][161];

struct Shift{int c,di; vector<unsigned long>w;};
map<pair<int,int>,vector<Shift>> cache;
const vector<Shift>& stencil(int N,int r){
    auto [it,added]=cache.try_emplace({N,r});
    if(!added)return it->second;
    int p=N%2,D=min(N/2,globalK);
    for(int a=0;a<=r;a++)for(int b=0;b<=r-a;b++){
        int c=r-a-b,di=(1-p+r)/2-a;
        Shift sh{c,di,vector<unsigned long>(ix(D+1))};
        for(int k=0;k<=D;k++)for(int i=0;i<=k;i++){
            int E[3]={2*i+1-p,2*(k-i)+p,2*(N/2-k)+p};
            int h[3]={a,b,c};
            long B[3],S[3];
            for(int j=0;j<3;j++){
                int t=E[j]+r-h[j];
                B[j]=C[t][h[j]];
                S[j]=(h[j]&&t)?C[t-1][h[j]-1]:0;
            }
            // Good inversion: product of the three binomials times the
            // Jacobian 1-u*v-v*w-w*u-2*u*v*w, coefficientwise.
            long wt=B[0]*B[1]*B[2]-S[0]*S[1]*B[2]-B[0]*S[1]*S[2]
                    -S[0]*B[1]*S[2]-2*S[0]*S[1]*S[2];
            if(i+di>=0 && i+di<=k+c && k+c<=(N+r)/2){
                require(wt>=0,"negative insertion count");
                sh.w[ix(k,i)]=wt;
            }
        }
        it->second.push_back(move(sh));
    }
    return it->second;
}
V insert(const V&H,int N,int r,int oldK,int oldI,int K,int I){
    int D=min(K,(N+r)/2);
    V out(ix(D+1));
    for(auto &sh:stencil(N,r)){
        int kmax=min({oldK,N/2,D-sh.c});
        for(int k=0;k<=kmax;k++){
            int lo=max(0,-sh.di);
            int hi=min({k,oldI,I-sh.di,k+sh.c-sh.di});
            int u=ix(k,lo),v=ix(k+sh.c,lo+sh.di);
            for(int j=lo;j<=hi;j++,u++,v++)
                if(sh.w[u])mpz_addmul_ui(out[v].get_mpz_t(),H[u].get_mpz_t(),sh.w[u]);
        }
    }
    return out;
}

int signZ(const Z&z){return mpz_sgn(z.get_mpz_t());}
int bits(const Z&z){return mpz_sizeinbase(z.get_mpz_t(),2);}
int bound(const V&q,bool rev){
    int m=q.size()-1,res=-100000,b=bits(q[rev?m:0]);
    for(int j=1;j<=m;j++){
        auto &v=q[rev?m-j:j];
        if(v!=0){int t=bits(v)-b+1;res=max(res,t>0?(t+j-1)/j:t/j);}
    }
    return 1+res;
}
constexpr int ZERO=-10000000;
int eval(const V&q,int key){
    if(key==ZERO)return signZ(q.back());
    // key=256*e+j denotes (256+j)*2^(e-8), 0<=j<256.
    int e=key>=0?key/256:-((255-key)/256),h=256+key-256*e;
    e-=8;
    while(!(h&1)){h/=2;e++;}
    Z v=q[0],tmp;
    for(int j=1;j<(int)q.size();j++){
        if(h!=1)mpz_mul_ui(v.get_mpz_t(),v.get_mpz_t(),h);
        if(e>=0){
            if(e)mpz_mul_2exp(v.get_mpz_t(),v.get_mpz_t(),e);
            v+=q[j];
        }else{
            mpz_mul_2exp(tmp.get_mpz_t(),q[j].get_mpz_t(),-e*j);
            v+=tmp;
        }
    }
    return signZ(v);
}
map<pair<int,int>,vector<int>> oldMesh;
long long reused=0;
bool certify(const V&q,int N,int i){
    if(q.front()==0||q.back()==0)return false;
    int m=q.size()-1;
    auto &saved=oldMesh[{N,i}];
    bool good=((int)saved.size()==m+1);
    map<int,int> vals;
    for(int k:saved){
        int s=eval(q,k);
        vals[k]=s;
    }
    int prev=0;
    for(auto [k,s]:vals){if(!s||s==prev)good=false;prev=s;}
    if(good){reused++;return true;}
    const int lo=-bound(q,true),hi=bound(q,false);
    vals[ZERO]=signZ(q.back());
    auto add=[&](int k){if(!vals.count(k))vals[k]=eval(q,k);};
    auto extract=[&](){
        vector<vector<int>> runs;
        int last=0;
        for(auto [k,s]:vals)if(s){
            if(s!=last){runs.emplace_back();last=s;}
            runs.back().push_back(k);
        }
        require((int)runs.size()<=m+1,"too many sign changes");
        if((int)runs.size()!=m+1)return false;
        saved.clear();
        for(auto &r:runs)saved.push_back(r[r.size()/2]);
        saved.front()=ZERO;
        return true;
    };
    for(int e=lo;e<=hi;e++)add(256*e);
    if(extract())return true;
    for(int step=128;step>=1;step/=2){
        for(int e=lo;e<min(hi,32);e++)
            for(int j=step;j<256;j+=2*step)add(256*e+j);
        if(extract())return true;
    }
    for(int step=128;step>=1;step/=2){
        for(int e=max(32,lo);e<hi;e++)
            for(int j=step;j<256;j+=2*step)add(256*e+j);
        if(extract())return true;
    }
    return false;
}

struct Node{
    map<int,unique_ptr<Node>> ch;
    int K=-1,I=-1,group=-9;
    vector<int> rows;
};
struct Counts{int rows=0;long long Q=0,P=0;};
map<int,Counts> grouped;
Counts total;
void registerWord(Node&root,const vector<int>&w,int group){
    int N=accumulate(w.begin(),w.end(),0);
    vector<int> rows;
    for(int i=0;i<3;i++)if((N/2-i)/2>8)rows.push_back(i);
    if(rows.empty())return;
    Node *at=&root;
    for(int r:w){
        auto &p=at->ch[r];
        if(!p)p=make_unique<Node>();
        at=p.get();
    }
    require(at->group==-9,"duplicate composition");
    at->group=group;at->rows=rows;
    for(int i:rows){
        at->K=max(at->K,i+(N/2-i)/2);
        at->I=max(at->I,i);
    }
}
void propagate(Node&u,int N){
    for(auto &[r,p]:u.ch){
        propagate(*p,N+r);
        u.K=max(u.K,p->K);
        // I changes by (1-N%2+r)/2-a with 0<=a<=r.
        u.I=max(u.I,p->I+r-(1-N%2+r)/2);
    }
}
void walk(Node&u,const V&H,int N,vector<int>&word){
    for(int i:u.rows){
        int d=N/2-i,m=d/2;
        V c(m+1),q(m+1);
        for(int j=0;j<=m;j++){
            c[j]=H[ix(i+j,i)];
            q[j]=c[j];
            for(int h=0;h<j;h++)
                mpz_submul(q[j].get_mpz_t(),q[h].get_mpz_t(),binomZ[d-2*h][j-h].get_mpz_t());
        }
        for(int j=1;j<=m;j+=2)q[j]=-q[j];
        require(c[0]>0,"unexpected degree drop");
        if(!certify(q,N,i)){
            cout<<"CHECK "<<i<<" ";
            for(size_t j=0;j<word.size();j++)cout<<(j?",":"")<<word[j];
            cout<<" ";
            for(int j=0;j<=d;j++)cout<<(j?",":"")<<c[min(j,d-j)];
            cout<<endl;
            exit(42);
        }
        auto &g=grouped[u.group];g.rows++;g.Q+=m;g.P+=d;
        total.rows++;total.Q+=m;total.P+=d;
        if(L>=16 && g.rows==3*L)
            cout<<"GROUP L="<<L<<" a="<<u.group<<" rows="<<g.rows<<" Q_intervals="<<g.Q
                <<" simple_negative_P_zeros="<<g.P<<" elapsed="<<sec()<<endl;
    }
    for(auto &[r,p]:u.ch){
        V out=insert(H,N,r,u.K,u.I,p->K,p->I);
        word.push_back(r);walk(*p,out,N+r,word);word.pop_back();
    }
}
void run(int ell,int low,int high){
    L=ell;firstGroup=low;lastGroup=high;Node root;
    grouped.clear();total={};cache.clear();oldMesh.clear();reused=0;
    int words=0;
    for(int a=max(-1,low);a<=min(L,high);a++)for(int b=1;b<=L;b++){
        vector<int>w;
        auto fill=[&](int r,int k){w.insert(w.end(),k,r);};
        if(a==-1){fill(3,b);fill(5,L);fill(2,L);}
        else {fill(2,L);fill(5,a);fill(3,b);fill(5,L-a);}
        registerWord(root,w,a);
        if((accumulate(w.begin(),w.end(),0)/2)/2>8)words++;
    }
    propagate(root,0);globalK=root.K;
    vector<int>w;walk(root,V{Z(1)},0,w);
    cout<<"TOTAL L="<<L<<" compositions="<<words<<" rows="<<total.rows
        <<" Q_intervals="<<total.Q<<" simple_negative_P_zeros="<<total.P
        <<" reused_meshes="<<reused<<" elapsed="<<sec()<<endl;
}
int main(int argc,char**argv){
    static_assert(sizeof(long)>=8);
    for(int n=0;n<335;n++){
        C[n][0]=1;
        for(int j=1;j<=5&&j<=n;j++)C[n][j]=C[n-1][j]+C[n-1][j-1];
    }
    for(int n=0;n<=160;n++)for(int j=0;j<=n;j++)
        mpz_bin_uiui(binomZ[n][j].get_mpz_t(),n,j);
    // Compare the new insertion implementation with the independently
    // computed degree-20 example from turn 1, including its middle term.
    globalK=10;V H{Z(1)};int N=0;
    for(int r:{2,2,2,2,5,5,3,3,3,3,5,5}){H=insert(H,N,r,10,10,10,10);N+=r;}
    require(H[ix(10,0)]==Z("15331133515246470643809284532440")
            && H[ix(1,0)]==Z("834590292114"),"example mismatch");
    if(argc==4)run(atoi(argv[1]),atoi(argv[2]),atoi(argv[3]));
    else {run(4,-1,4);run(16,-1,16);run(32,-1,32);}
}
'''

def sturm(line):
    from sympy import Poly, symbols, ZZ
    _, i, word, coefficients = line.split()
    P = [int(x) for x in coefficients.split(",")]
    t = symbols("t")
    f = Poly.from_list(P[::-1], t, domain=ZZ).sqf_part()
    seq = [f, f.diff()]
    while seq[-1].degree() > 0:
        A, B = seq[-2:]
        R = A.prem(B)
        assert not R.is_zero
        correction = -1 if B.LC() > 0 or (A.degree()-B.degree()+1)%2 == 0 else 1
        seq.append((R*correction).primitive()[1])
    def variations(neg):
        signs = [(1 if p.LC()>0 else -1)*(-1 if neg and p.degree()%2 else 1) for p in seq]
        return sum(a!=b for a,b in zip(signs, signs[1:]))
    vm, vp = variations(True), variations(False)
    print("STURM composition", word, "i", i, "squarefree degree", f.degree(),
          "V(-inf),V(+inf)", (vm,vp), flush=True)
    if vm-vp < f.degree():
        print("COUNTEREXAMPLE ascending P", P, flush=True)

with tempfile.TemporaryDirectory(prefix="schett_run_") as tmp:
    path = Path(tmp)
    (path/"switch.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    if not cc:
        raise RuntimeError("C++ compiler unavailable")
    build = subprocess.run([cc,"-std=c++17","-O3",str(path/"switch.cpp"),"-lgmpxx","-lgmp",
                            "-o",str(path/"switch")], capture_output=True, text=True)
    if build.returncode:
        raise RuntimeError(build.stderr[:3000])
    proc = subprocess.Popen([str(path/"switch")], stdout=subprocess.PIPE, text=True)
    for line in proc.stdout:
        if line.startswith("CHECK "):
            sturm(line)
        else:
            print(line.rstrip(), flush=True)
    status=proc.wait()
    if status not in (0,42):
        raise RuntimeError(f"search exited {status}")
```
