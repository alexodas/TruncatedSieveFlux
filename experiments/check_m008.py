"""Finite exact checks for the M008 working note. Python 3.10+, standard library."""
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm, isqrt

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

def coefficients(limit, overrides):
    a = [0, 1]
    for n in range(2, limit + 1):
        p = next(d for d in range(2, n + 1) if n % d == 0)
        a.append(0 if (n // p) % p == 0 else overrides.get(p, -1) * a[n // p])
    return a

def kernel(n, d):
    return F(gcd(n,d)**2 - 1, 12*n*d)

def jump(a, n):
    return a[n]**2 * kernel(n,n) + 2*a[n]*sum(a[d]*kernel(n,d) for d in range(1,n))

def weight(a, n, r):
    return sum(a[d] * F(gcd(n,d)**2-1, d) for d in range(1,r+1))

def odd_sum(a,p):
    return sum(F(a[i],i) for i in range(1,p,2))

def check_columns():
    a = coefficients(512,{})
    count = 0
    for n in range(2,513,2):
        w = F(0)
        for r in range(2,257):
            w += a[r]*F(gcd(n,r)**2-1,r)
            assert w
            if r >= 10:
                q = next(q for q in range(r//2, r//4, -1) if prime(q) and (q>=7 or r<15))
                assert 2*q <= r < 4*q
                t = 3*q<=r
                residue = (1 if t else 3) if n%q == 0 else (25 if t and n%3 == 0 else 9)
                x = 6*q*w
                assert x.denominator % q and (x.numerator-residue*x.denominator)%q == 0
            count += 1
    print('Nonzero column weights, including modular checks for R >= 10:',count)

def check_periods():
    a = coefficients(12,{})
    T= lcm(*range(1,13))
    row=[0]*T
    rows=[row]
    for n in range(1,13):
        row=[v + a[n]*(2*(m%n)-n+1)*(T//n) for m,v in enumerate(row)]
        assert sum(row)==0
        rows.append(row)
    def cov(n,r):
        return F(sum(x*y for x,y in zip(rows[n],rows[r])),4*T**3)
    for n in range(1,13):
        assert cov(n,n)-cov(n-1,n-1)==jump(a,n)
        for r in range(2,13):
            assert 12*n*(cov(n,r)-cov(n-1,r))==a[n]*weight(a,n,r)
    print('Direct complete-period comparison for cutoffs 1 to 12, T =',T)

def check_signs():
    primes = [p for p in range(3,24,2) if prime(p)]
    seen = set()
    for values in product([-1,1],repeat=len(primes)):
        a = coefficients(46, dict(zip(primes,values)))
        v=[F(0)]
        for n in range(1,47):
            v.append(v[-1]+jump(a,n))
        samples=tuple(v[2*p] for p in primes)
        assert samples not in seen
        seen.add(samples)
        signs={}
        for p, sample in zip(primes,samples):
            trial=coefficients(2*p,signs)
            prev=sum(jump(trial,n) for n in range(1,2*p))
            assert prev==v[2*p-1]
            signs[p]=(16*p*p*(sample-prev)-1)/(2*p*odd_sum(trial,p))
            assert signs[p]==a[p]
    print('Distinct diagonal records decoded for arbitrary prime sign choices through 23:',len(seen))

def check_precision():
    pairs=[(p,next((l,h) for l in range(p//2+1,p) if prime(l)
                   for h in range(l+1,p) if prime(h) and 5*p*(h-l)>l*h))
           for p in range(13,53) if prime(p)]
    print('Pairs for primes from 13 through 47:',pairs)
    count=0
    for p,(l,h) in pairs:
        assert F(p,l)-F(p,h)>F(1,5)
        for kind in range(4):
            a=coefficients(p*h,{q:1 for q in range(3,p+1,2) if q%4==kind or kind==0})
            vals=[]
            for ell in (l,h):
                n=p*ell
                M=sum(F(a[j],j) for j in range(1,p) if j%ell)
                vals.append(abs(M))
                B=sum(F(a[j],j) for j in range(1,ell))
                assert 12*n*n*jump(a,n)==n*n-1+2*p*(ell*ell-1)*a[p]*M+2*ell*(p*p-1)*a[ell]*B
                count+=1
            assert max(vals)>F(1,10*p)
    print('Exact two-prime variance identities:', count)

if __name__ == '__main__':
    check_periods()
    check_columns()
    check_signs()
    check_precision()
