type t

val empty : t

val add : t -> Term.t -> t

val add_mutex : ?guard:Term.t -> t -> Term.t -> Term.t -> t

val add_at_most_one : ?guard:Term.t -> t -> Term.t list -> t

val add_completion : ?guard:Term.t -> t -> Term.t array -> t

val add_emission_exclusion : t -> name:string -> Term.t list -> t * Term.t

val properties : t -> Property.t list
