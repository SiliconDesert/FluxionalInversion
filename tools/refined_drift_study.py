import math, random
from collections import Counter
# expected log2 drift per step under k,l ~ Geometric(1/2) i.i.d. (the natural model for a "random" odd x)
def coarse(d): return 116 if d==2 else 62 if d==3 else 35
E_coarse=E_ref=E_true=0.0
for k in range(1,80):
    for l in range(1,80):
        p=2.0**(-k-l); d=k+l
        E_coarse+=p*math.log2(coarse(d)/48)
        E_ref+=p*math.log2((27+2**k)/(3*2**d))
        E_true+=p*math.log2(9/2**d)
print("expected log2 drift per B-step: coarse v9 %.3f | refined (k,l) %.3f | idealised 9/2^d %.3f"%(E_coarse,E_ref,E_true))
def B(x):
    y=9*x-1; k=0
    while y%2==0: y//=2; k+=1
    m=y+1; l=0
    while m%2==0: m//=2; l+=1
    return m,k,l
N=400000; CAP=3000
res={'coarse':Counter(),'ref':Counter()}; fail={'coarse':[], 'ref':[]}
lag=[]; maxn={'coarse':0,'ref':0}
for x0 in range(3,N,2):
    x=x0; n=0; Pc=1; Pr=1; D=0; fc=fr=None; desc=None; hit1=False
    while n<CAP and not(fc and fr):
        x,k,l=B(x) if False else (None,None,None)
        break
    # re-run properly
    x=x0; n=0; Pc=1; Pr=1; D=0
    xs=x0
    while n<CAP:
        nx,k,l=B(xs); d=k+l
        Pc*= coarse(d); Pr*= (27+2**k); D+=d; n+=1; xs=nx
        if desc is None and xs<x0: desc=n
        if fc is None and Pc<=48**n: fc=n
        if fr is None and Pr<=3**n*2**D: fr=n
        if xs==1: hit1=True; break
        if fc and fr: break
    for name,f in (('coarse',fc),('ref',fr)):
        if f is None: fail[name].append((x0,'reaches 1' if hit1 else 'cap'))
        else: maxn[name]=max(maxn[name],f)
tot=(N-3)//2+ (1 if (N-3)%2 else 0)
print("odd x in [3,%d): %d"%(N,tot))
for name in ('coarse','ref'):
    bad=[f for f in fail[name]]
    print(name,"certificate fires for %d (%.2f%%); not before orbit reaches 1 / cap: %d; max cert step %d"%(tot-len(bad),100*(tot-len(bad))/tot,len(bad),maxn[name]))
    print("   first few failures:",bad[:8])
