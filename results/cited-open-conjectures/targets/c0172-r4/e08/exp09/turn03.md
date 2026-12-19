```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# The symmetries checked in turn 2 let both halves use identical local
# labels. Thus for each fixed seam tuple the join is a table paired with
# itself, not a requirement that the two private colorings coincide.
def edges(faces):
    return {tuple(sorted(e)) for f in faces for e in combinations(f, 2)}

cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using I = int64_t;
using Hist = unordered_map<uint32_t,int>;
const int pc[16]={0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4};
// Allowed colors for one remaining neighbor, given the other colors.
int allow1[16];
using Tab = void(*)(const int*,Hist&);
void run(const char* name,int s,const vector<int>& tested,
         const vector<int>& sharedN,Tab tab,I expected){
    int z[8]={1}, digits[8]={};
    I total=0, keys=0;
    auto visit=[&](auto&& rec,int p,int k)->void{
        if(p<s){
            for(int j=0;j<min(4,k+1);j++){
                digits[p]=j; z[p]=1<<j;
                rec(rec,p+1,max(k,j+1));
            }
            return;
        }
        Hist h;
        tab(z,h);
        if(h.empty()) return;
        keys+=h.size();
        // Preserve the full joint mask tuple in h. For the contraction
        // only, masks already containing three colors are equivalent.
        int dim[8],rep[8][16],idx[8][16]={},stride[8],len=1;
        for(int i=0;i<int(tested.size());i++){
            int base=0;
            for(int j=0;j<s;j++) if(sharedN[i]>>j&1) base|=z[j];
            dim[i]=0;stride[i]=len;
            for(int m=0;m<16;m++) if((m&base)==base){
                int a=pc[m]>=3?15:m, t=0;
                while(t<dim[i] && rep[i][t]!=a) ++t;
                if(t==dim[i]) rep[i][dim[i]++]=a;
                idx[i][m]=t;
            }
            len*=dim[i];
        }
        vector<I> x(len);
        for(auto [key,mult]:h){
            int at=0;
            for(int i=0;i<int(tested.size());i++){
                at+=stride[i]*idx[i][key&15];key>>=4;
            }
            x[at]+=mult;
        }
        vector<I> y=x,tmp(len);
        for(int i=0;i<int(tested.size());i++){
            int d=dim[i],w=stride[i];
            for(int j=0;j<len;j+=w*d)
                for(int l=0;l<w;l++) for(int a=0;a<d;a++){
                    I n=0;
                    for(int b=0;b<d;b++)
                        if(pc[rep[i][a]|rep[i][b]]>=3)
                            n+=y[j+l+w*b];
                    tmp[j+l+w*a]=n;
                }
            y.swap(tmp);
        }
        I n=0;for(int j=0;j<len;j++) n+=x[j]*y[j];
        const int weight[]={0,1,3,6,6}; // first seam vertex pinned to 0
        total+=weight[k]*n;
    };
    visit(visit,1,1);
    cout<<name<<" joint_half_keys="<<keys<<" pinned="<<total<<endl;
    if(expected>=0 && total!=expected) exit(3);
}
'''
main = ['for(int m=0;m<16;m++) allow1[m]=pc[m]>=3?15:pc[m]==2?15^m:0;']
def initializer(xs):
    return '{'+','.join(map(str,xs))+'}'
def mask(xs):
    return '('+'|'.join(f'a{v}' for v in sorted(xs))+')' if xs else '0'

for mode, s in [('cut',8),('path',4)]:
    F = [frozenset(f) for i in range(8) for f in
         [(i,(i+1)%8,8+i),(i,8+(i-1)%8,8+i),(16,8+(i-1)%8,8+i)]]
    E = edges(F)
    if mode=='cut':
        E.remove((0,1))
        F=[f for f in F if not {0,1}<=f]
    assert E==edges(F)
    N=[{b if a==v else a for a,b in E if v in (a,b)} for v in range(17)]
    seam=set(range(s))
    for job,(label,U) in enumerate([
        ('unmarked',set(range(17))),('all_marked',set()),
        ('protect_endpoints',{0,1 if mode=='cut' else 3}),('universal',None)
    ]):
        M=[f for f in F if U is None or f.isdisjoint(U)]
        untouched=set(range(17)) if U is None else set(range(17))-set().union(*M)
        T=sorted(seam & untouched)
        groups=[(set(e),2) for e in sorted(edges(M))]
        groups += [(N[v],3) for v in sorted(untouched-seam)]
        watched=set().union(*(N[v] for v in T))-seam
        assert 16 not in watched
        # Put the seam-affecting colors first so many private completions
        # can increment a joint-mask cell in a single operation.
        pref=([15,7,8,9,10,11,4,12,5,13,6,14] if mode=='path'
              else list(range(8,16)))
        order=sorted(pref,key=lambda v:v not in watched)
        assert set(order)==set(range(s,16))
        name=mode+'_'+label
        body=[f'void {name}(const int* z,Hist& h){{']
        body.extend(f'const int a{i}=z[{i}];' for i in range(s))
        body.append('const int dom0=15;')
        assigned=set(seam)
        pending=list(groups)
        dom='dom0'
        w=len(watched)
        for t in range(len(order)+1):
            if t:
                v=order[t-1]
                body.append(f'for(int a{v}=1;a{v}<16;a{v}*=2){{')
                assigned.add(v)
            fail=('continue' if t else 'return')+';'
            ready=[g for g in pending if g[0]-{16}<=assigned]
            pending=[g for g in pending if g not in ready]
            partial=[]
            for g,d in ready:
                if 16 in g:
                    m=mask(g-{16})
                    partial.append(f'(15^{m})' if d==2 else f'allow1[{m}]')
                elif d==2:
                    a,b=sorted(g)
                    body.append(f'if(a{a}==a{b}) {fail}')
                else:
                    body.append(f'if(pc[{mask(g)}]<3) {fail}')
            if partial:
                new=f'd{t}'
                body.append(f'const int {new}='+ '&'.join([dom]+partial)+';')
                body.append(f'if(!{new}) {fail}')
                dom=new
            if t==w:
                body.append('int cnt=0;')
        assert not pending
        body.append(f'cnt+=pc[{dom}];')
        body.extend('}' for _ in range(len(order)-w))
        key='|'.join(f'(uint32_t({mask(N[v])})<<{4*i})' for i,v in enumerate(T)) or '0'
        body.append(f'if(cnt) h[{key}]+=cnt;')
        body.extend('}' for _ in range(w+1))
        cpp+='\n'.join(body)+'\n'
        shared=[sum(1<<j for j in N[v]&seam) for v in T]
        expected=([32438688689262,7926,225120,2604][job] if mode=='cut'
                  else 21492 if label=='universal' else -1)
        main.append(f'run("{name}",{s},{initializer(T)},{initializer(shared)},'
                    f'{name},{expected}LL);')

# Structured binding to an unordered_map element gives a const key.
cpp=cpp.replace('for(auto [key,mult]:h){',
                'for(auto entry:h){uint32_t key=entry.first;int mult=entry.second;')
cpp+='int main(){\n'+'\n'.join(main)+'\n}\n'
with TemporaryDirectory() as td:
    src=Path(td)/'join.cpp'
    exe=Path(td)/'join'
    src.write_text(cpp)
    subprocess.run(['c++','-O3','-std=c++17',str(src),'-o',str(exe)],check=True)
    subprocess.run([str(exe)],check=True)
```
