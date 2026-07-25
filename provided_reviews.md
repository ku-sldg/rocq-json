Review #1A
===========================================================================

Overall merit
-------------
3. Weak accept

Reviewer expertise
------------------
3. Knowledgeable

Paper summary
-------------
This abstract presents a JSON (de)serialiser deriver for inductive data types of Rocq, implemented in Elpi. The motivation of the work is to let verified programs communicate without going through unverified (de)serialisers.

Comments for authors
--------------------
I think this is potentially a useful addition to the Rocq ecosystem. However, I have the impression that the abstract is not very upfront about its limitations, or, the fact that this is work in progress. The title says "*Certified* JSON Derivers" and Section 1 says:

> rocq-json provides exactly the missing boundary contract for this producer-to-consumer case.

However, the last paragraph of Section 2 says that the deriver, as of now, does not automatically prove the correctness of (de)serialiser (the `canonical_jsonification` field of the `Jsonfiable` typeclass). In addition, one would need a parser (from string to the `JSON` data type in Rocq) and a printer, and to prove them correct, to establish end-to-end verification.

Providing a pointer to the implementation would allow readers to obtain more information about the work. For example, it's unclear to me if the present work is based on the coq-json (https://nam10.safelinks.protection.outlook.com/?url=https%3A%2F%2Fgithub.com%2Fliyishuai%2Fcoq-json%2F&data=05%7C02%7C30wthomas%40ku.edu%7Cdff29eb7640b4739a46308decc7b77f8%7C3c176536afe643f5b96636feabbe3c1a%7C0%7C0%7C639173027869132581%7CUnknown%7CTWFpbGZsb3d8eyJFbXB0eU1hcGkiOnRydWUsIlYiOiIwLjAuMDAwMCIsIlAiOiJXaW4zMiIsIkFOIjoiTWFpbCIsIldUIjoyfQ%3D%3D%7C0%7C%7C%7C&sdata=yxyKONFfodZmWesoSBHyY%2FGSTns%2F7EmFJpkNDtylJ9Y%3D&reserved=0) library, which seems to provide a verified JSON parser/printer.

Similar ideas exist for other programming languages, e.g., ppx_deriving_yojson (https://nam10.safelinks.protection.outlook.com/?url=https%3A%2F%2Fgithub.com%2Focaml-ppx%2Fppx_deriving_yojson&data=05%7C02%7C30wthomas%40ku.edu%7Cdff29eb7640b4739a46308decc7b77f8%7C3c176536afe643f5b96636feabbe3c1a%7C0%7C0%7C639173027869161425%7CUnknown%7CTWFpbGZsb3d8eyJFbXB0eU1hcGkiOnRydWUsIlYiOiIwLjAuMDAwMCIsIlAiOiJXaW4zMiIsIkFOIjoiTWFpbCIsIldUIjoyfQ%3D%3D%7C0%7C%7C%7C&sdata=anD6AHzDgAho9nlO8tz5JzUk5BpWhayxZyNYO0Vc%2BAU%3D&reserved=0) and ATD (https://nam10.safelinks.protection.outlook.com/?url=https%3A%2F%2Fgithub.com%2Fahrefs%2Fatd&data=05%7C02%7C30wthomas%40ku.edu%7Cdff29eb7640b4739a46308decc7b77f8%7C3c176536afe643f5b96636feabbe3c1a%7C0%7C0%7C639173027869183280%7CUnknown%7CTWFpbGZsb3d8eyJFbXB0eU1hcGkiOnRydWUsIlYiOiIwLjAuMDAwMCIsIlAiOiJXaW4zMiIsIkFOIjoiTWFpbCIsIldUIjoyfQ%3D%3D%7C0%7C%7C%7C&sdata=PAvLHsr4uDHrktvtLzXdM%2BoBA%2B3gG9Y%2B3UkttYbwgk4%3D&reserved=0), although they probably do not produce correctness proofs.

As such, I recommend weak accept.

# Minor comments

> If the two components are connected by *hand-written* JSON serialization code

What you mean is probably "unverified" rather than "hand-written"; one can manually implement (de)serialisation and verify it, although that would be *tedious* (which is the whole point of derivers).

> The user-facing interface is intentionally small: define a datatype and invoke the existing coq-elpi derive framework.

If this refers to the derive plugin bundled in Rocq-Elpi, I would suggest citing the ITP'19 paper "Deriving Proved Equality Tests in Coq-Elpi: Stronger Induction Principles for Containers in Coq".

> The implementation uses coq-elpi [1]

I suggest citing Enrico Tassi's HDR thesis instead: https://nam10.safelinks.protection.outlook.com/?url=https%3A%2F%2Ftheses.hal.science%2Fhal-05294918v1&data=05%7C02%7C30wthomas%40ku.edu%7Cdff29eb7640b4739a46308decc7b77f8%7C3c176536afe643f5b96636feabbe3c1a%7C0%7C0%7C639173027869206338%7CUnknown%7CTWFpbGZsb3d8eyJFbXB0eU1hcGkiOnRydWUsIlYiOiIwLjAuMDAwMCIsIlAiOiJXaW4zMiIsIkFOIjoiTWFpbCIsIldUIjoyfQ%3D%3D%7C0%7C%7C%7C&sdata=OjZz2B%2BlUJxdKjcb1z33QxJ2DazELuKLwAmyq2%2F5Muo%3D&reserved=0.


* * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * *


Review #1B
===========================================================================

Overall merit
-------------
3. Weak accept

Reviewer expertise
------------------
2. Some familiarity

Paper summary
-------------
This paper presents an Elpi library for JSON serialisation of Rocq data: given a Rocq type, it generates functions to and from a JSON format, as well as a round-trip theorem showing that deserialising a serialised value yields the original object.

Input/output of data is typically a blind spot of formal verification, this seems like a worthy goal. Despite this, I found the paper a bit shallow: it left me with a lot of questions on this interesting project! I still believe it should be accepted, but I recommend that these questions be addressed in the Rocqshop talk.

Comments for authors
--------------------
Here are some questions I would have liked to see answered in the paper.

**Motivation.** You say “Verified Rocq components often communicate through ordinary formats after extraction.” I don't know of such pipelines. Do you have any concrete examples? Or, even better, of bugs coming from it?

**JSON type.** You indirectly explain a bit what the type JSON looks like in Sec. 2, however it would be nice to actually see what it looks like, this would make a nice complement to the `Jsonifiable` class.

**Errors.** You mention some work on error reporting in Sec. 2, what does the error concretely look like? Would it be a good example for other Elpi plugins? Plugins tend to have unscrutable error messages, and particularly Elpi ones, I believe this would be an interesting discussion topic with other Rocq experts at the workshop.

**Plugin implementation.** Your description of the plugin's inner working at the end of Sec. 2 is very succinct, I wanted to hear more! Did you face any challenges? Did you take inspiration from other similar projects, like Elpi's "reference use case" to derive equality checks or serialisation derivers in other languages? Do you think it is imaginable to cover the 47% of the stdlib you don't cover yet? What would it take?

**Related work.** You do not discuss related work at all, but unless I'm mistaken, Lean also has some support for working with JSON. I would have found it interesting to see a comparison between the two approaches. I guess that in your case being able to use Elpi might make a big difference? Or is it actually not that important?
